import Mathlib

/-!
# Insider optimality (the "best-response half" of Back's theorem), discrete-time verification

`KyleBackLoss.lean` derives the economic loss from the Kyle–Back / Bass information structure but
ASSUMES that the insider trades the bridge strategy.  Here we prove the optimality half in the
`N`-step Kyle model with Gaussian-type (square-integrable) noise: given ANY linear pricing rule
`p_{i+1} = p_i + λ_i (x_i + u_i)` (`λ_i > 0`, second-order condition `α_{i+1} λ_i < 1`), the
linear strategy `x_i = β_i (v − p_i)` maximises the insider's expected profit
`E Σ_i (v − p_{i+1}) x_i` over ALL admissible strategies (`x_i` `F_i`-measurable, square integrable),
by an exact identity (`profit_eq`): expected profit = value − Σ c_i E (x_i − β_i (v−p_i))², with
`c_i = λ_i (1 − α_{i+1} λ_i) > 0`.  Hence optimal ⇔ a.e. equal to the linear strategy.
No `sorry`, standard axioms only.
-/

open MeasureTheory ProbabilityTheory

namespace Fama.ThmJ.BackOptimality

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- primitives: terminal value `v`, initial price `p0` (both `F 0`-measurable, `L²`), noise `u i`
(`F (i+1)`-measurable, independent of `F i`, mean `0`, variance `s i`). -/
structure Model (P : Measure Ω) (F : Filtration ℕ m0) where
  v : Ω → ℝ
  p0 : Ω → ℝ
  u : ℕ → Ω → ℝ
  s : ℕ → ℝ
  hv : MemLp v 2 P
  hv_m : Measurable[F 0] v
  hp0 : MemLp p0 2 P
  hp0_m : Measurable[F 0] p0
  hu : ∀ i, MemLp (u i) 2 P
  hu_m : ∀ i, Measurable[F (i+1)] (u i)
  hu_ind : ∀ i, Indep (MeasurableSpace.comap (u i) inferInstance) (F i) P
  hu_mean : ∀ i, ∫ ω, u i ω ∂P = 0
  hu_var : ∀ i, ∫ ω, (u i ω) ^ 2 ∂P = s i

/-- price path under a strategy: `p_{i+1} = p_i + λ_i (x_i + u_i)`. -/
noncomputable def price {F : Filtration ℕ m0} (M : Model P F) (lam : ℕ → ℝ) (x : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0 => M.p0
  | i+1 => fun ω => price M lam x i ω + lam i * (x i ω + M.u i ω)

/-- admissible strategy: `x i` is `F i`-measurable and square integrable. -/
structure Adm {F : Filtration ℕ m0} (M : Model P F) (x : ℕ → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable[F i] (x i)
  memLp : ∀ i, MemLp (x i) 2 P

/-- insider's total profit over steps `0..N-1`. -/
noncomputable def profit {F : Filtration ℕ m0} (M : Model P F) (lam : ℕ → ℝ) (x : ℕ → Ω → ℝ)
    (N : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range N, (M.v ω - price M lam x (i+1) ω) * x i ω

section
variable {F : Filtration ℕ m0} (M : Model P F) (lam : ℕ → ℝ) {x : ℕ → Ω → ℝ}

lemma price_props (hx : Adm M x) (i : ℕ) :
    MemLp (price M lam x i) 2 P ∧ Measurable[F i] (price M lam x i) := by
  induction i with
  | zero => exact ⟨M.hp0, M.hp0_m⟩
  | succ i ih =>
    refine ⟨?_, ?_⟩
    · have : price M lam x (i+1) = fun ω => price M lam x i ω + lam i * (x i ω + M.u i ω) := rfl
      rw [this]
      exact ih.1.add (((hx.memLp i).add (M.hu i)).const_mul (lam i))
    · have : price M lam x (i+1) = fun ω => price M lam x i ω + lam i * (x i ω + M.u i ω) := rfl
      rw [this]
      have h1 : Measurable[F (i+1)] (price M lam x i) := ih.2.mono (F.mono (Nat.le_succ i)) le_rfl
      have h2 : Measurable[F (i+1)] (x i) := (hx.meas i).mono (F.mono (Nat.le_succ i)) le_rfl
      exact h1.add ((h2.add (M.hu_m i)).const_mul (lam i))

lemma memLp_d (hx : Adm M x) (i : ℕ) : MemLp (fun ω => M.v ω - price M lam x i ω) 2 P :=
  M.hv.sub (price_props M lam hx i).1

lemma measurable_d (hx : Adm M x) (i : ℕ) :
    Measurable[F i] (fun ω => M.v ω - price M lam x i ω) :=
  ((M.hv_m.mono (F.mono (Nat.zero_le i)) le_rfl)).sub (price_props M lam hx i).2

lemma int_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P := by
  have := MemLp.integrable_mul (p := 2) (q := 2) hf hg
  exact this

lemma int_sq {f : Ω → ℝ} (hf : MemLp f 2 P) : Integrable (fun ω => f ω ^ 2) P := by
  simpa [sq] using int_mul hf hf

/-- `E[u_i · g] = 0` for `F i`-measurable `L²` `g`. -/
lemma int_u_mul (i : ℕ) {g : Ω → ℝ} (hgm : Measurable[F i] g) (hg : MemLp g 2 P) :
    ∫ ω, M.u i ω * g ω ∂P = 0 := by
  have hind : IndepFun (M.u i) g P := by
    have h := indep_of_indep_of_le_right (M.hu_ind i) hgm.comap_le
    exact h
  have := hind.integral_mul_eq_mul_integral (M.hu i).aestronglyMeasurable hg.aestronglyMeasurable
  simpa [Pi.mul_apply, M.hu_mean i] using this

end

/-- backward coefficients: `α_N = 0`, `α_i = α_{i+1} + (1−2α_{i+1}λ_i)²/(4λ_i(1−α_{i+1}λ_i))`,
`δ_i = δ_{i+1} + α_{i+1} λ_i² s_i`, with `λ_i>0`, `α_{i+1}λ_i<1` (second-order condition). -/
structure Coeff (lam α δ s : ℕ → ℝ) (N : ℕ) : Prop where
  hN : α N = 0
  hδN : δ N = 0
  hlam : ∀ i < N, 0 < lam i
  hsoc : ∀ i < N, α (i+1) * lam i < 1
  hα : ∀ i < N, α i = α (i+1) + (1 - 2 * α (i+1) * lam i) ^ 2 / (4 * (lam i * (1 - α (i+1) * lam i)))
  hδ : ∀ i < N, δ i = δ (i+1) + α (i+1) * lam i ^ 2 * s i

/-- the second-order coefficient `c_i`. -/
noncomputable def cc (lam α : ℕ → ℝ) (i : ℕ) : ℝ := lam i * (1 - α (i+1) * lam i)

/-- the linear best-response coefficient `β_i`. -/
noncomputable def bet (lam α : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 - 2 * α (i+1) * lam i) / (2 * cc lam α i)

lemma cc_pos {lam α δ s : ℕ → ℝ} {N : ℕ} (h : Coeff lam α δ s N) {i : ℕ} (hi : i < N) :
    0 < cc lam α i := by
  unfold cc
  exact mul_pos (h.hlam i hi) (by linarith [h.hsoc i hi])

lemma alpha_eq {lam α δ s : ℕ → ℝ} {N : ℕ} (h : Coeff lam α δ s N) {i : ℕ} (hi : i < N) :
    α i = α (i+1) + cc lam α i * (bet lam α i) ^ 2 := by
  have hc := cc_pos h hi
  rw [h.hα i hi]
  unfold bet
  have : cc lam α i = lam i * (1 - α (i+1) * lam i) := rfl
  rw [← this]
  field_simp
  ring

section
variable {F : Filtration ℕ m0} (M : Model P F) {lam α δ : ℕ → ℝ} {N : ℕ}

/-- value-function proxy `T_j = α_j E(v−p_j)² + δ_j`. -/
noncomputable def T (lam α δ : ℕ → ℝ) (x : ℕ → Ω → ℝ) (j : ℕ) : ℝ :=
  α j * ∫ ω, (M.v ω - price M lam x j ω) ^ 2 ∂P + δ j

/-- one-step exact identity. -/
theorem step (h : Coeff lam α δ M.s N) {x : ℕ → Ω → ℝ} (hx : Adm M x) {i : ℕ} (hi : i < N) :
    ∫ ω, (M.v ω - price M lam x (i+1) ω) * x i ω ∂P
      = T M lam α δ x i - T M lam α δ x (i+1)
        - cc lam α i * ∫ ω, (x i ω - bet lam α i * (M.v ω - price M lam x i ω)) ^ 2 ∂P := by
  set a := α (i+1) with ha
  set l := lam i with hl
  set c := cc lam α i with hc
  set b := bet lam α i with hb
  have hcpos := cc_pos h hi
  have hαi : α i = a + c * b ^ 2 := alpha_eq h hi
  have hδi := h.hδ i hi
  have hcdef : c = l * (1 - a * l) := rfl
  have hbc : 2 * c * b = 1 - 2 * a * l := by
    have : b = (1 - 2 * a * l) / (2 * c) := rfl
    have hc0 : c ≠ 0 := hcpos.ne'
    rw [this]; field_simp
  -- pieces
  set d : Ω → ℝ := fun ω => M.v ω - price M lam x i ω with hd
  have hdm := memLp_d M lam hx i
  have hdq : Integrable (fun ω => d ω ^ 2) P := int_sq hdm
  have hxm := hx.memLp i
  have hd1 := memLp_d M lam hx (i+1)
  have hE : MemLp (fun ω => x i ω - b * d ω) 2 P := hxm.sub (hdm.const_mul b)
  have hg : MemLp (fun ω => x i ω + 2 * a * (d ω - l * x i ω)) 2 P :=
    hxm.add ((hdm.sub (hxm.const_mul l)).const_mul (2 * a))
  have hgm : Measurable[F i] (fun ω => x i ω + 2 * a * (d ω - l * x i ω)) :=
    (hx.meas i).add (((measurable_d M lam hx i).sub ((hx.meas i).const_mul l)).const_mul (2 * a))
  have hu0 := int_u_mul M i hgm hg
  have hu2 : Integrable (fun ω => M.u i ω ^ 2) P := int_sq (M.hu i)
  have hug : Integrable (fun ω => M.u i ω * (x i ω + 2 * a * (d ω - l * x i ω))) P :=
    int_mul (M.hu i) hg
  have hAI : Integrable (fun ω => (M.v ω - price M lam x (i+1) ω) * x i ω) P := int_mul hd1 hxm
  have hBI : Integrable (fun ω => (M.v ω - price M lam x (i+1) ω) ^ 2) P := int_sq hd1
  have hEI : Integrable (fun ω => (x i ω - b * d ω) ^ 2) P := int_sq hE
  have hpt : ∀ ω, (M.v ω - price M lam x (i+1) ω) * x i ω
      = (α i * d ω ^ 2 + δ i) - (a * (M.v ω - price M lam x (i+1) ω) ^ 2 + δ (i+1))
        - c * (x i ω - b * d ω) ^ 2
        - l * (M.u i ω * (x i ω + 2 * a * (d ω - l * x i ω)))
        + a * l ^ 2 * (M.u i ω ^ 2 - M.s i) := by
    intro ω
    have hp : price M lam x (i+1) ω = price M lam x i ω + l * (x i ω + M.u i ω) := rfl
    have hdω : d ω = M.v ω - price M lam x i ω := rfl
    have : M.v ω - price M lam x (i+1) ω = d ω - l * x i ω - l * M.u i ω := by
      rw [hp]; rw [hdω]; ring
    rw [this]
    have hδi' : δ i = δ (i+1) + a * l ^ 2 * M.s i := hδi
    linear_combination (-(d ω) ^ 2) * hαi - hδi' + (x i ω) ^ 2 * hcdef - (x i ω) * d ω * hbc
  have hA : ∫ ω, (M.v ω - price M lam x (i+1) ω) * x i ω ∂P
      = ∫ ω, ((α i * d ω ^ 2 + δ i) - (a * (M.v ω - price M lam x (i+1) ω) ^ 2 + δ (i+1))
        - c * (x i ω - b * d ω) ^ 2
        - l * (M.u i ω * (x i ω + 2 * a * (d ω - l * x i ω)))
        + a * l ^ 2 * (M.u i ω ^ 2 - M.s i)) ∂P := by
    congr 1; funext ω; exact hpt ω
  rw [hA]
  have i1 : Integrable (fun ω => α i * d ω ^ 2 + δ i) P := (hdq.const_mul _).add (integrable_const _)
  have i2 : Integrable (fun ω => a * (M.v ω - price M lam x (i+1) ω) ^ 2 + δ (i+1)) P :=
    (hBI.const_mul _).add (integrable_const _)
  have i3 : Integrable (fun ω => c * (x i ω - b * d ω) ^ 2) P := hEI.const_mul _
  have i4 : Integrable (fun ω => l * (M.u i ω * (x i ω + 2 * a * (d ω - l * x i ω)))) P :=
    hug.const_mul _
  have i5 : Integrable (fun ω => a * l ^ 2 * (M.u i ω ^ 2 - M.s i)) P :=
    (hu2.sub (integrable_const _)).const_mul _
  have k1 := integral_add (((i1.sub i2).sub i3).sub i4) i5
  have k2 := integral_sub ((i1.sub i2).sub i3) i4
  have k3 := integral_sub (i1.sub i2) i3
  have k4 := integral_sub i1 i2
  simp only [Pi.sub_apply, Pi.add_apply] at k1 k2 k3 k4
  rw [k1, k2, k3, k4, integral_add (hdq.const_mul _) (integrable_const _),
    integral_add (hBI.const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_sub hu2 (integrable_const _),
    hu0, M.hu_var i]
  simp only [T, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero]
  have : ∫ ω, d ω ^ 2 ∂P = ∫ ω, (M.v ω - price M lam x i ω) ^ 2 ∂P := rfl
  rw [this]
  ring

/-- **Exact profit identity**: expected profit = value − Σ c_i · (squared deviation from the
linear strategy).  `V0 = α_0 E(v−p_0)² + δ_0`. -/
theorem profit_eq (h : Coeff lam α δ M.s N) {x : ℕ → Ω → ℝ} (hx : Adm M x) :
    ∫ ω, profit M lam x N ω ∂P
      = (α 0 * ∫ ω, (M.v ω - M.p0 ω) ^ 2 ∂P + δ 0)
        - ∑ i ∈ Finset.range N, cc lam α i *
            ∫ ω, (x i ω - bet lam α i * (M.v ω - price M lam x i ω)) ^ 2 ∂P := by
  have hint : ∀ i ∈ Finset.range N,
      Integrable (fun ω => (M.v ω - price M lam x (i+1) ω) * x i ω) P := fun i _ =>
    int_mul (memLp_d M lam hx (i+1)) (hx.memLp i)
  unfold profit
  rw [integral_finsetSum _ hint]
  have hsum : ∀ n ≤ N, ∑ i ∈ Finset.range n, ∫ ω, (M.v ω - price M lam x (i+1) ω) * x i ω ∂P
      = T M lam α δ x 0 - T M lam α δ x n
        - ∑ i ∈ Finset.range n, cc lam α i *
            ∫ ω, (x i ω - bet lam α i * (M.v ω - price M lam x i ω)) ^ 2 ∂P := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), step M h hx (by omega), Finset.sum_range_succ]
      ring
  rw [hsum N le_rfl]
  have hTN : T M lam α δ x N = 0 := by simp [T, h.hN, h.hδN]
  have hT0 : T M lam α δ x 0 = α 0 * ∫ ω, (M.v ω - M.p0 ω) ^ 2 ∂P + δ 0 := rfl
  rw [hTN, hT0]; ring

/-- **Optimality over all admissible strategies**: expected profit ≤ `V0`. -/
theorem profit_le (h : Coeff lam α δ M.s N) {x : ℕ → Ω → ℝ} (hx : Adm M x) :
    ∫ ω, profit M lam x N ω ∂P ≤ α 0 * ∫ ω, (M.v ω - M.p0 ω) ^ 2 ∂P + δ 0 := by
  rw [profit_eq M h hx]
  have : 0 ≤ ∑ i ∈ Finset.range N, cc lam α i *
      ∫ ω, (x i ω - bet lam α i * (M.v ω - price M lam x i ω)) ^ 2 ∂P := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (cc_pos h (Finset.mem_range.1 hi)).le
      (integral_nonneg fun ω => sq_nonneg _)
  linarith

/-- the linear (Bachelier/bridge-type) feedback strategy, with its own price path. -/
noncomputable def linPrice (M : Model P F) (lam α : ℕ → ℝ) : ℕ → Ω → ℝ
  | 0 => M.p0
  | i+1 => fun ω => linPrice M lam α i ω +
      lam i * (bet lam α i * (M.v ω - linPrice M lam α i ω) + M.u i ω)

/-- the linear strategy `x_i = β_i (v − p_i)`. -/
noncomputable def linStrat (M : Model P F) (lam α : ℕ → ℝ) (i : ℕ) : Ω → ℝ :=
  fun ω => bet lam α i * (M.v ω - linPrice M lam α i ω)

lemma linPrice_eq (M : Model P F) (lam α : ℕ → ℝ) (i : ℕ) :
    linPrice M lam α i = price M lam (linStrat M lam α) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext ω
    show linPrice M lam α i ω + _ = price M lam (linStrat M lam α) i ω + _
    simp only [linStrat]; rw [ih]

lemma linStrat_adm (M : Model P F) (lam α : ℕ → ℝ) : Adm M (linStrat M lam α) := by
  -- by strong induction on the price path built from the linear strategy
  have key : ∀ i, MemLp (linPrice M lam α i) 2 P ∧ Measurable[F i] (linPrice M lam α i) := by
    intro i
    induction i with
    | zero => exact ⟨M.hp0, M.hp0_m⟩
    | succ i ih =>
      have e : linPrice M lam α (i+1) = fun ω => linPrice M lam α i ω +
          lam i * (bet lam α i * (M.v ω - linPrice M lam α i ω) + M.u i ω) := rfl
      rw [e]
      refine ⟨ih.1.add ((((M.hv.sub ih.1).const_mul _).add (M.hu i)).const_mul _), ?_⟩
      have h1 : Measurable[F (i+1)] (linPrice M lam α i) := ih.2.mono (F.mono (Nat.le_succ i)) le_rfl
      have h0 : Measurable[F (i+1)] M.v := M.hv_m.mono (F.mono (Nat.zero_le _)) le_rfl
      exact h1.add ((((h0.sub h1).const_mul _).add (M.hu_m i)).const_mul _)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact ((M.hv_m.mono (F.mono (Nat.zero_le i)) le_rfl).sub (key i).2).const_mul _
  · exact (M.hv.sub (key i).1).const_mul _

/-- **The linear strategy attains the bound**, and is the unique a.e. maximiser:
expected profit `= V0` iff `x_i = β_i (v − p_i)` a.e. for every `i < N`. -/
theorem linear_optimal (h : Coeff lam α δ M.s N) :
    ∫ ω, profit M lam (linStrat M lam α) N ω ∂P
      = α 0 * ∫ ω, (M.v ω - M.p0 ω) ^ 2 ∂P + δ 0 := by
  rw [profit_eq M h (linStrat_adm M lam α)]
  have : ∑ i ∈ Finset.range N, cc lam α i *
      ∫ ω, (linStrat M lam α i ω - bet lam α i *
        (M.v ω - price M lam (linStrat M lam α) i ω)) ^ 2 ∂P = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have : ∀ ω, linStrat M lam α i ω - bet lam α i *
        (M.v ω - price M lam (linStrat M lam α) i ω) = 0 := by
      intro ω; rw [← linPrice_eq]; simp [linStrat]
    simp [this]
  rw [this]; ring

theorem optimal_iff_linear (h : Coeff lam α δ M.s N) {x : ℕ → Ω → ℝ} (hx : Adm M x) :
    ∫ ω, profit M lam x N ω ∂P = α 0 * ∫ ω, (M.v ω - M.p0 ω) ^ 2 ∂P + δ 0 ↔
      ∀ i < N, x i =ᵐ[P] fun ω => bet lam α i * (M.v ω - price M lam x i ω) := by
  rw [profit_eq M h hx]
  have hnn : ∀ i ∈ Finset.range N, 0 ≤ cc lam α i *
      ∫ ω, (x i ω - bet lam α i * (M.v ω - price M lam x i ω)) ^ 2 ∂P := fun i hi =>
    mul_nonneg (cc_pos h (Finset.mem_range.1 hi)).le (integral_nonneg fun ω => sq_nonneg _)
  constructor
  · intro heq
    have hz : ∑ i ∈ Finset.range N, cc lam α i *
        ∫ ω, (x i ω - bet lam α i * (M.v ω - price M lam x i ω)) ^ 2 ∂P = 0 := by linarith
    intro i hi
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz i (Finset.mem_range.2 hi)
    have hc := cc_pos h hi
    have h0 : ∫ ω, (x i ω - bet lam α i * (M.v ω - price M lam x i ω)) ^ 2 ∂P = 0 := by
      rcases mul_eq_zero.1 hi0 with h1 | h1
      · exact absurd h1 hc.ne'
      · exact h1
    have hE : MemLp (fun ω => x i ω - bet lam α i * (M.v ω - price M lam x i ω)) 2 P :=
      (hx.memLp i).sub ((memLp_d M lam hx i).const_mul _)
    have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (int_sq hE)).1 h0
    filter_upwards [this] with ω hω
    have : (x i ω - bet lam α i * (M.v ω - price M lam x i ω)) ^ 2 = 0 := hω
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  · intro hae
    have : ∑ i ∈ Finset.range N, cc lam α i *
        ∫ ω, (x i ω - bet lam α i * (M.v ω - price M lam x i ω)) ^ 2 ∂P = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have : (fun ω => (x i ω - bet lam α i * (M.v ω - price M lam x i ω)) ^ 2) =ᵐ[P] 0 := by
        filter_upwards [hae i (Finset.mem_range.1 hi)] with ω hω
        simp [hω]
      rw [integral_congr_ae this]; simp
    rw [this]; ring

end

end Fama.ThmJ.BackOptimality
