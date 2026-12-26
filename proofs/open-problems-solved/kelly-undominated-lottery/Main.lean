import Mathlib

/-!
# The Undominated-Lottery Conjecture for Simultaneous Kelly Bets

Source: Ruslan Tepelyan and Daniel Lam,
"Efficient Multivariate Kelly Optimization Reveals Sigmoidal Scaling Laws",
arXiv:2604.24723v2 (q-fin.MF, 29 April 2026), footnote 4, p. 6.

We prove the conjecture in FULL (for every step n = 1, ..., N and every
finite set S of independent binary lotteries): if lottery L₂ dominates L₁
(i.e. μ(L₁) ≤ μ(L₂) and Sharpe(L₁) ≤ Sharpe(L₂), with at least one strict),
then for ANY finitely supported strictly positive random wealth W > 0
independent of the new lottery, the optimal log-growth strictly increases:

  Φ_W(L₁) < Φ_W(L₂).

Consequently, at every step of stepwise optimal selection, adding L₂
yields strictly higher expected log-wealth than adding L₁, so no dominated
lottery can ever be the stepwise maximizer.
-/

noncomputable section

open Finset Real Set Filter Topology

namespace KellyUndominated

/-! ## Section 1: Two elementary logarithmic inequalities -/

/-- For every t > 0, log(1 + t) > t / (1 + t). -/
lemma log_one_add_sub_div_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.log (1 + t) - t / (1 + t) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - x / (1 + x)
  have hcont : ContinuousOn g (Ici 0) := by
    intro x hx
    have h1x : (1 + x : ℝ) ≠ 0 := by linarith [mem_Ici.mp hx]
    have hlog : ContinuousAt (fun y : ℝ => Real.log (1 + y)) x :=
      (continuousAt_const.add continuousAt_id).log h1x
    have hdiv : ContinuousAt (fun y : ℝ => y / (1 + y)) x :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) h1x
    exact (hlog.sub hdiv).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (x / (1 + x) ^ 2) x := by
    intro x hx
    have hxpos : 0 < x := mem_Ioi.mp hx
    have h1x : (1 + x : ℝ) ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
      simpa [zero_add] using this.log h1x
    have h2 : HasDerivAt (fun y : ℝ => y / (1 + y)) (1 / (1 + x) ^ 2) x := by
      have hden : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
      have hd := (hasDerivAt_id x).fun_div hden h1x
      have heq : (1 * (1 + x) - x * 1) / (1 + x) ^ 2 = 1 / (1 + x) ^ 2 := by
        field_simp; ring
      simpa only [id_eq, heq] using hd
    have hsub := h1.sub h2
    convert hsub using 1
    field_simp
    ring
  have hmono : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x hx).deriv]
    have hxpos : 0 < x := mem_Ioi.mp hx
    positivity
  have h0 : g 0 = 0 := by simp [g]
  rw [← h0]
  exact hmono (Set.self_mem_Ici) (le_of_lt ht) ht

/-- For every t > 0, (t² + 2t) / (1 + t) > 2 log(1 + t). -/
lemma quad_sub_two_log_pos {t : ℝ} (ht : 0 < t) :
    0 < (t ^ 2 + 2 * t) / (1 + t) - 2 * Real.log (1 + t) := by
  let g : ℝ → ℝ := fun x => (x ^ 2 + 2 * x) / (1 + x) - 2 * Real.log (1 + x)
  have hcont : ContinuousOn g (Ici 0) := by
    intro x hx
    have h1x : (1 + x : ℝ) ≠ 0 := by linarith [mem_Ici.mp hx]
    have hdiv : ContinuousAt (fun y : ℝ => (y ^ 2 + 2 * y) / (1 + y)) x :=
      ((continuousAt_id.pow 2).add (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) h1x
    have hlog : ContinuousAt (fun y : ℝ => 2 * Real.log (1 + y)) x :=
      continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log h1x)
    exact (hdiv.sub hlog).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (x ^ 2 / (1 + x) ^ 2) x := by
    intro x hx
    have hxpos : 0 < x := mem_Ioi.mp hx
    have h1x : (1 + x : ℝ) ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ => (y ^ 2 + 2 * y) / (1 + y))
        ((x ^ 2 + 2 * x + 2) / (1 + x) ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ => y ^ 2 + 2 * y) (2 * x + 2) x := by
        simpa [Pi.add_apply] using ((hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id x).const_mul 2))
      have hden : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
      have hd := hnum.fun_div hden h1x
      have heq : ((2 * x + 2) * (1 + x) - (x ^ 2 + 2 * x) * 1) / (1 + x) ^ 2 =
          (x ^ 2 + 2 * x + 2) / (1 + x) ^ 2 := by field_simp; ring
      rwa [heq] at hd
    have h2 : HasDerivAt (fun y : ℝ => 2 * Real.log (1 + y)) (2 / (1 + x)) x := by
      have hden : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
      have hd := (hden.log h1x).const_mul 2
      have heq : 2 * (1 / (1 + x)) = 2 / (1 + x) := by ring
      rwa [heq] at hd
    convert h1.fun_sub h2 using 1
    field_simp
    ring
  have hmono : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x hx).deriv]
    have hxpos : 0 < x := mem_Ioi.mp hx
    positivity
  have h0 : g 0 = 0 := by simp [g]
  rw [← h0]
  exact hmono Set.self_mem_Ici (le_of_lt ht) ht

/-! ## Section 2: Elementary real-analysis monotonicity lemma -/

/-- A continuous function on [a, b] that is locally strictly right-increasing
at every point u ∈ [a, b) satisfies f a < f b. -/
lemma lt_of_continuousOn_of_right_inc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hinc : ∀ u ∈ Ico a b, ∃ δ > 0, ∀ v ∈ Ioc u (min (u + δ) b), f u < f v) :
    f a < f b := by
  -- First show that for any c ∈ [a, b), f c ≤ f b.
  have hle : ∀ c ∈ Ico a b, f c ≤ f b := by
    intro c hc
    let E : Set ℝ := {x ∈ Icc c b | ∀ y ∈ Icc c x, f c ≤ f y}
    have hE_ne : E.Nonempty := ⟨c, ⟨le_rfl, le_of_lt hc.2⟩, fun y hy => by
      have : y = c := le_antisymm hy.2 hy.1
      subst this; exact le_rfl⟩
    have hE_bdd : BddAbove E := ⟨b, fun x hx => hx.1.2⟩
    let s := sSup E
    have hs_mem : s ∈ Icc c b := by
      refine ⟨le_csSup hE_bdd ⟨⟨le_rfl, le_of_lt hc.2⟩, fun y hy => by
        have : y = c := le_antisymm hy.2 hy.1; subst this; exact le_rfl⟩, ?_⟩
      exact csSup_le hE_ne (fun x hx => hx.1.2)
    have hfc_le : ∀ y ∈ Ico c s, f c ≤ f y := by
      intro y hy
      have ⟨x, hxE, hyx⟩ : ∃ x ∈ E, y < x := by
        by_contra h
        push Not at h
        exact absurd (csSup_le hE_ne h) (not_le_of_gt hy.2)
      exact hxE.2 y ⟨hy.1, le_of_lt hyx⟩
    have hs_in_E : s ∈ E := by
      refine ⟨hs_mem, ?_⟩
      intro y hy
      rcases lt_or_eq_of_le hy.2 with hys | rfl
      · exact hfc_le y ⟨hy.1, hys⟩
      · -- By continuity at s (since s ≥ c and if s = c trivial)
        rcases eq_or_lt_of_le hs_mem.1 with hsc | hsc
        · rw [← hsc]
        · have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
          have hcont_s : ContinuousWithinAt f (Icc c b) s :=
            (hcont.mono hsub).continuousWithinAt hs_mem
          have hcont_Ico : Tendsto f (𝓝[Ico c s] s) (𝓝 (f s)) :=
            (hcont_s.mono (fun (y : ℝ) (hy : y ∈ Ico c s) => ⟨hy.1, le_trans (le_of_lt hy.2) hs_mem.2⟩)).tendsto
          have : (𝓝[Ico c s] s).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (ne_of_lt hsc)]
            exact ⟨le_of_lt hsc, le_rfl⟩
          exact ge_of_tendsto hcont_Ico (eventually_of_mem self_mem_nhdsWithin (fun y hy => hfc_le y hy))
    have hs_eq : s = b := by
      by_contra hne
      have hlt : s < b := lt_of_le_of_ne hs_mem.2 hne
      have hs_Ico : s ∈ Ico a b := ⟨le_trans hc.1 hs_mem.1, hlt⟩
      obtain ⟨δ, hδ, hv⟩ := hinc s hs_Ico
      let r := min (s + δ) b
      have hsr : s < r := lt_min (by linarith) hlt
      have hr_in_E : r ∈ E := by
        refine ⟨⟨le_trans hs_mem.1 (le_of_lt hsr), min_le_right _ _⟩, ?_⟩
        intro y hy
        rcases le_or_gt y s with hys | hys
        · exact hs_in_E.2 y ⟨hy.1, hys⟩
        · exact le_trans (hs_in_E.2 s ⟨hs_mem.1, le_rfl⟩)
            (le_of_lt (hv y ⟨hys, hy.2⟩))
      exact not_le_of_gt hsr (le_csSup hE_bdd hr_in_E)
    rw [hs_eq] at hs_in_E
    exact hs_in_E.2 b ⟨le_of_lt hc.2, le_rfl⟩
  -- Now step slightly right from a, then apply hle.
  obtain ⟨δ, hδ, hv⟩ := hinc a ⟨le_rfl, hab⟩
  let a' := min (a + δ) b
  have haa' : a < a' := lt_min (by linarith) hab
  have ha'_le_b : a' ≤ b := min_le_right _ _
  have hfa_lt : f a < f a' := hv a' ⟨haa', le_rfl⟩
  rcases eq_or_lt_of_le ha'_le_b with heq | hlt
  · rwa [← heq]
  · exact lt_of_lt_of_le hfa_lt (hle a' ⟨le_of_lt haa', hlt⟩)

/-! ## Section 3: Binary lotteries and (μ, s²) reparameterization -/

/-- A binary lottery: wins `b > 0` with probability `p ∈ (0, 1)`, else loses `1`,
with strictly positive expected return `p(1 + b) > 1`. -/
structure BinaryLottery where
  /-- Probability of winning. -/
  p : ℝ
  /-- Payoff per unit staked when winning. -/
  b : ℝ
  p_pos : 0 < p
  p_lt_one : p < 1
  b_pos : 0 < b
  edge_pos : 1 < p * (1 + b)

/-- Expected return μ = p(1 + b) - 1 of a binary lottery. -/
def BinaryLottery.mu (L : BinaryLottery) : ℝ := L.p * (1 + L.b) - 1

/-- Variance σ² = p(1 - p)(1 + b)² of a binary lottery. -/
def BinaryLottery.var (L : BinaryLottery) : ℝ := L.p * (1 - L.p) * (1 + L.b) ^ 2

/-- Squared Sharpe ratio μ² / σ² of a binary lottery. -/
def BinaryLottery.sharpeSq (L : BinaryLottery) : ℝ := (L.mu) ^ 2 / L.var

/-- Sharpe ratio μ / √σ² of a binary lottery. -/
def BinaryLottery.sharpe (L : BinaryLottery) : ℝ := L.mu / Real.sqrt L.var

lemma BinaryLottery.mu_pos (L : BinaryLottery) : 0 < L.mu := by
  unfold mu; linarith [L.edge_pos]

lemma BinaryLottery.var_pos (L : BinaryLottery) : 0 < L.var := by
  unfold var
  have h1 : 0 < 1 - L.p := by linarith [L.p_lt_one]
  have h2 : 0 < 1 + L.b := by linarith [L.b_pos]
  have hp := L.p_pos
  positivity

lemma BinaryLottery.sharpeSq_pos (L : BinaryLottery) : 0 < L.sharpeSq := by
  unfold sharpeSq
  exact div_pos (sq_pos_of_pos L.mu_pos) L.var_pos

lemma BinaryLottery.sharpe_pos (L : BinaryLottery) : 0 < L.sharpe := by
  unfold sharpe
  exact div_pos L.mu_pos (Real.sqrt_pos.mpr L.var_pos)

lemma BinaryLottery.sharpe_lt_iff_sharpeSq_lt (L₁ L₂ : BinaryLottery) :
    L₁.sharpe < L₂.sharpe ↔ L₁.sharpeSq < L₂.sharpeSq := by
  have h1 : L₁.sharpe ^ 2 = L₁.sharpeSq := by
    unfold sharpe sharpeSq
    rw [div_pow, Real.sq_sqrt (le_of_lt L₁.var_pos)]
  have h2 : L₂.sharpe ^ 2 = L₂.sharpeSq := by
    unfold sharpe sharpeSq
    rw [div_pow, Real.sq_sqrt (le_of_lt L₂.var_pos)]
  rw [← h1, ← h2]
  constructor
  · intro h; exact sq_lt_sq' (by linarith [L₁.sharpe_pos, L₂.sharpe_pos]) h
  · intro h
    by_contra hle
    push Not at hle
    exact not_le_of_gt h (sq_le_sq' (by linarith [L₁.sharpe_pos, L₂.sharpe_pos]) hle)

lemma BinaryLottery.sharpe_le_iff_sharpeSq_le (L₁ L₂ : BinaryLottery) :
    L₁.sharpe ≤ L₂.sharpe ↔ L₁.sharpeSq ≤ L₂.sharpeSq := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, sharpe_lt_iff_sharpeSq_lt]
  have h1 : L₁.sharpe ^ 2 = L₁.sharpeSq := by
    unfold sharpe sharpeSq
    rw [div_pow, Real.sq_sqrt (le_of_lt L₁.var_pos)]
  have h2 : L₂.sharpe ^ 2 = L₂.sharpeSq := by
    unfold sharpe sharpeSq
    rw [div_pow, Real.sq_sqrt (le_of_lt L₂.var_pos)]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [← h1, ← h2, h])
  · rintro (h | h)
    · exact Or.inl h
    · right
      have hsq : L₁.sharpe ^ 2 = L₂.sharpe ^ 2 := by rw [h1, h2, h]
      nlinarith [L₁.sharpe_pos, L₂.sharpe_pos]

/-- Odds ratio x = p / (1 - p) = s² ((1 + μ) / μ)². -/
def paramX (μ s2 : ℝ) : ℝ := s2 * ((1 + μ) / μ) ^ 2

/-- Win probability p = x / (1 + x). -/
def paramP (μ s2 : ℝ) : ℝ := paramX μ s2 / (1 + paramX μ s2)

/-- Loss probability q = 1 / (1 + x). -/
def paramQ (μ s2 : ℝ) : ℝ := 1 / (1 + paramX μ s2)

/-- Win payoff b = μ + (1 + μ) / x. -/
def paramB (μ s2 : ℝ) : ℝ := μ + (1 + μ) / paramX μ s2

lemma paramX_pos {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) : 0 < paramX μ s2 := by
  unfold paramX
  positivity

lemma paramP_pos {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) : 0 < paramP μ s2 := by
  unfold paramP
  have hx := paramX_pos hμ hs
  positivity

lemma paramQ_pos {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) : 0 < paramQ μ s2 := by
  unfold paramQ
  have hx := paramX_pos hμ hs
  positivity

lemma paramB_pos {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) : 0 < paramB μ s2 := by
  unfold paramB
  have hx := paramX_pos hμ hs
  positivity

lemma paramP_add_paramQ {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) :
    paramP μ s2 + paramQ μ s2 = 1 := by
  unfold paramP paramQ
  have hx := paramX_pos hμ hs
  have h1x : (1 + paramX μ s2) ≠ 0 := by linarith
  field_simp
  ring

lemma paramP_eq_of_lottery (L : BinaryLottery) :
    paramP L.mu L.sharpeSq = L.p := by
  unfold paramP paramX BinaryLottery.sharpeSq BinaryLottery.var BinaryLottery.mu
  have hp := L.p_pos
  have h1p : 0 < 1 - L.p := by linarith [L.p_lt_one]
  have h1b : 0 < 1 + L.b := by linarith [L.b_pos]
  have hmu : 0 < L.p * (1 + L.b) - 1 := by linarith [L.edge_pos]
  field_simp
  ring

lemma paramB_eq_of_lottery (L : BinaryLottery) :
    paramB L.mu L.sharpeSq = L.b := by
  unfold paramB paramX BinaryLottery.sharpeSq BinaryLottery.var BinaryLottery.mu
  have hp := L.p_pos
  have h1p : 0 < 1 - L.p := by linarith [L.p_lt_one]
  have h1b : 0 < 1 + L.b := by linarith [L.b_pos]
  have hmu : 0 < L.p * (1 + L.b) - 1 := by linarith [L.edge_pos]
  field_simp
  ring

lemma param_edge_eq {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) :
    paramP μ s2 * (1 + paramB μ s2) = 1 + μ := by
  unfold paramP paramB
  have hx := paramX_pos hμ hs
  field_simp
  ring

lemma param_pb_sub_q {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) :
    paramP μ s2 * paramB μ s2 - paramQ μ s2 = μ := by
  have he := param_edge_eq hμ hs
  have hpq := paramP_add_paramQ hμ hs
  linarith

lemma param_pb_eq_q_mul {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) :
    paramP μ s2 * paramB μ s2 = paramQ μ s2 * (1 + μ * (1 + paramX μ s2)) := by
  unfold paramP paramB paramQ
  have hx := paramX_pos hμ hs
  field_simp
  ring

/-! ## Section 4: Finitely supported strictly positive random wealth -/

/-- A finitely supported strictly positive random variable representing the
existing portfolio wealth `W = 1 + ∑_{j ∈ S} w_j r_j` independent of the new lottery. -/
structure FinWealth (Ω : Type*) [Fintype Ω] where
  /-- Wealth in each outcome (strictly positive). -/
  W : Ω → ℝ
  /-- Probability of each outcome (nonnegative, summing to 1). -/
  prob : Ω → ℝ
  W_pos : ∀ ω, 0 < W ω
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  prob_sum : ∑ ω, prob ω = 1

/-- Minimum wealth across all outcomes (positive when Ω is nonempty). -/
def FinWealth.minW {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fw.W

lemma FinWealth.minW_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω) :
    0 < fw.minW := by
  unfold minW
  rw [Finset.lt_inf'_iff]
  intro ω _
  exact fw.W_pos ω

lemma FinWealth.minW_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω) (ω : Ω) :
    fw.minW ≤ fw.W ω :=
  Finset.inf'_le fw.W (Finset.mem_univ ω)

/-- Expected log-wealth when staking fraction `w` on binary lottery `(μ, s²)`
on top of independent wealth `fw`. -/
def phi {Ω : Type*} [Fintype Ω] (fw : FinWealth Ω) (μ s2 w : ℝ) : ℝ :=
  ∑ ω, fw.prob ω * (paramP μ s2 * Real.log (fw.W ω + w * paramB μ s2) +
                    paramQ μ s2 * Real.log (fw.W ω - w))

/-- Derivative of `phi` with respect to stake `w`. -/
def dphiW {Ω : Type*} [Fintype Ω] (fw : FinWealth Ω) (μ s2 w : ℝ) : ℝ :=
  ∑ ω, fw.prob ω * (paramP μ s2 * paramB μ s2 / (fw.W ω + w * paramB μ s2) -
                    paramQ μ s2 / (fw.W ω - w))

/-- Optimal log-growth over stakes `w ∈ [0, minW)`. -/
def Phi {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω) (μ s2 : ℝ) : ℝ :=
  sSup (phi fw μ s2 '' Ico 0 fw.minW)

/-! ## Section 5: Derivatives of `phi` in `w`, `s²`, and `μ` -/

lemma hasDerivAt_phi_w {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    {μ s2 w : ℝ} (hμ : 0 < μ) (hs : 0 < s2) (hw0 : 0 ≤ w) (hwm : w < fw.minW) :
    HasDerivAt (fun y => phi fw μ s2 y) (dphiW fw μ s2 w) w := by
  unfold phi dphiW
  apply HasDerivAt.fun_sum
  intro ω _
  have hW : w < fw.W ω := lt_of_lt_of_le hwm (fw.minW_le ω)
  have hb := paramB_pos hμ hs
  have hpos1 : fw.W ω + w * paramB μ s2 ≠ 0 := by nlinarith
  have hpos2 : fw.W ω - w ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y => Real.log (fw.W ω + y * paramB μ s2))
      (paramB μ s2 / (fw.W ω + w * paramB μ s2)) w := by
    have ha : HasDerivAt (fun y => fw.W ω + y * paramB μ s2) (paramB μ s2) w := by
      have hm := (hasDerivAt_id w).mul_const (paramB μ s2)
      simpa using (hasDerivAt_const w (fw.W ω)).fun_add hm
    exact ha.log hpos1
  have h2 : HasDerivAt (fun y => Real.log (fw.W ω - y)) (-1 / (fw.W ω - w)) w := by
    have ha : HasDerivAt (fun y => fw.W ω - y) (-1) w := by
      simpa using (hasDerivAt_const w (fw.W ω)).fun_sub (hasDerivAt_id w)
    exact ha.log hpos2
  convert ((h1.const_mul (paramP μ s2)).add (h2.const_mul (paramQ μ s2))).const_mul (fw.prob ω) using 1
  ring

/-- `dphiW` is strictly decreasing on `[0, minW)`. -/
lemma dphiW_strictAntiOn {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) :
    StrictAntiOn (fun w => dphiW fw μ s2 w) (Ico 0 fw.minW) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  unfold dphiW
  have hp := paramP_pos hμ hs
  have hq := paramQ_pos hμ hs
  have hb := paramB_pos hμ hs
  apply Finset.sum_lt_sum
  · intro ω _
    apply mul_le_mul_of_nonneg_left _ (fw.prob_nonneg ω)
    have hW1 : 0 < fw.W ω - w₁ := by linarith [fw.minW_le ω, hw₁.2]
    have hW2 : 0 < fw.W ω - w₂ := by linarith [fw.minW_le ω, hw₂.2]
    have hA1 : 0 < fw.W ω + w₁ * paramB μ s2 := by nlinarith [fw.W_pos ω, hw₁.1]
    have hA2 : 0 < fw.W ω + w₂ * paramB μ s2 := by nlinarith [fw.W_pos ω, hw₂.1]
    have t1 : paramP μ s2 * paramB μ s2 / (fw.W ω + w₂ * paramB μ s2) ≤
              paramP μ s2 * paramB μ s2 / (fw.W ω + w₁ * paramB μ s2) :=
      div_le_div_of_nonneg_left (by positivity) hA1 (by nlinarith)
    have t2 : paramQ μ s2 / (fw.W ω - w₁) ≤ paramQ μ s2 / (fw.W ω - w₂) :=
      div_le_div_of_nonneg_left (by positivity) hW2 (by linarith)
    linarith
  · have ⟨ω, hω⟩ : ∃ ω : Ω, 0 < fw.prob ω := by
      by_contra h
      push Not at h
      have hsum0 : ∑ ω, fw.prob ω = 0 :=
        Finset.sum_eq_zero (fun ω _ => le_antisymm (h ω) (fw.prob_nonneg ω))
      linarith [fw.prob_sum]
    refine ⟨ω, Finset.mem_univ ω, ?_⟩
    apply mul_lt_mul_of_pos_left _ hω
    have hW1 : 0 < fw.W ω - w₁ := by linarith [fw.minW_le ω, hw₁.2]
    have hW2 : 0 < fw.W ω - w₂ := by linarith [fw.minW_le ω, hw₂.2]
    have hA1 : 0 < fw.W ω + w₁ * paramB μ s2 := by nlinarith [fw.W_pos ω, hw₁.1]
    have hA2 : 0 < fw.W ω + w₂ * paramB μ s2 := by nlinarith [fw.W_pos ω, hw₂.1]
    have t1 : paramP μ s2 * paramB μ s2 / (fw.W ω + w₂ * paramB μ s2) <
              paramP μ s2 * paramB μ s2 / (fw.W ω + w₁ * paramB μ s2) :=
      div_lt_div_of_pos_left (by positivity) hA1 (by nlinarith)
    have t2 : paramQ μ s2 / (fw.W ω - w₁) < paramQ μ s2 / (fw.W ω - w₂) :=
      div_lt_div_of_pos_left (by positivity) hW2 (by linarith)
    linarith

lemma dphiW_zero_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) :
    0 < dphiW fw μ s2 0 := by
  unfold dphiW
  have hpb := param_pb_sub_q hμ hs
  have heq : ∀ ω, fw.prob ω * (paramP μ s2 * paramB μ s2 / (fw.W ω + 0 * paramB μ s2) -
      paramQ μ s2 / (fw.W ω - 0)) = fw.prob ω * (μ / fw.W ω) := by
    intro ω
    have hW := ne_of_gt (fw.W_pos ω)
    simp only [zero_mul, add_zero, sub_zero, ← sub_div, hpb]
  simp_rw [heq]
  have ⟨ω, hω⟩ : ∃ ω : Ω, 0 < fw.prob ω := by
    by_contra h
    push Not at h
    have hsum0 : ∑ ω, fw.prob ω = 0 :=
      Finset.sum_eq_zero (fun ω _ => le_antisymm (h ω) (fw.prob_nonneg ω))
    linarith [fw.prob_sum]
  exact Finset.sum_pos'
    (fun ω _ => mul_nonneg (fw.prob_nonneg ω) (div_nonneg (le_of_lt hμ) (le_of_lt (fw.W_pos ω))))
    ⟨ω, Finset.mem_univ ω, mul_pos hω (div_pos hμ (fw.W_pos ω))⟩

/-- A point `w* ∈ (0, minW)` with `dphiW fw μ s2 w* = 0` is the global maximizer
of `phi fw μ s2` on `[0, minW)`. -/
lemma isMaxOn_of_dphiW_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    {μ s2 ws : ℝ} (hμ : 0 < μ) (hs : 0 < s2) (hws : ws ∈ Ioo 0 fw.minW)
    (hfoc : dphiW fw μ s2 ws = 0) :
    ∀ w ∈ Ico 0 fw.minW, phi fw μ s2 w ≤ phi fw μ s2 ws := by
  intro w hw
  have hanti := dphiW_strictAntiOn fw hμ hs
  have hws_Ico : ws ∈ Ico 0 fw.minW := ⟨le_of_lt hws.1, hws.2⟩
  rcases lt_trichotomy w ws with hlt | rfl | hgt
  · have hmono : StrictMonoOn (phi fw μ s2) (Icc w ws) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc w ws)
      · intro x hx
        have hx' : x ∈ Ico 0 fw.minW := ⟨le_trans hw.1 hx.1, lt_of_le_of_lt hx.2 hws.2⟩
        exact (hasDerivAt_phi_w fw hμ hs hx'.1 hx'.2).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Ico 0 fw.minW := ⟨le_trans hw.1 (le_of_lt hx.1), lt_trans hx.2 hws.2⟩
        rw [(hasDerivAt_phi_w fw hμ hs hx'.1 hx'.2).deriv, ← hfoc]
        exact hanti hx' hws_Ico hx.2
    exact le_of_lt (hmono ⟨le_rfl, le_of_lt hlt⟩ ⟨le_of_lt hlt, le_rfl⟩ hlt)
  · exact le_rfl
  · have hanti_phi : StrictAntiOn (phi fw μ s2) (Icc ws w) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ws w)
      · intro x hx
        have hx' : x ∈ Ico 0 fw.minW := ⟨le_trans hws_Ico.1 hx.1, lt_of_le_of_lt hx.2 hw.2⟩
        exact (hasDerivAt_phi_w fw hμ hs hx'.1 hx'.2).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Ico 0 fw.minW := ⟨le_trans hws_Ico.1 (le_of_lt hx.1), lt_trans hx.2 hw.2⟩
        rw [(hasDerivAt_phi_w fw hμ hs hx'.1 hx'.2).deriv, ← hfoc]
        exact hanti hws_Ico hx' hx.1
    exact le_of_lt (hanti_phi ⟨le_rfl, le_of_lt hgt⟩ ⟨le_of_lt hgt, le_rfl⟩ hgt)

/-- Existence of the unique optimal stake `ws ∈ (0, minW)` solving `dphiW = 0`
(assuming the outcome achieving `minW` has positive probability). -/
lemma exists_opt_stake {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    (hmin_pos : ∃ ω₀ : Ω, fw.W ω₀ = fw.minW ∧ 0 < fw.prob ω₀)
    {μ s2 : ℝ} (hμ : 0 < μ) (hs : 0 < s2) :
    ∃ ws ∈ Ioo 0 fw.minW, dphiW fw μ s2 ws = 0 := by
  have ⟨ω₀, hW₀, hp₀⟩ := hmin_pos
  have hm := fw.minW_pos
  have hq := paramQ_pos hμ hs
  have hp := paramP_pos hμ hs
  have hb := paramB_pos hμ hs
  -- Bound the sum of all positive terms p*b / (W ω + w*b) ≤ p*b / minW.
  let M : ℝ := paramP μ s2 * paramB μ s2 / fw.minW
  -- Choose w₁ ∈ (0, minW) close enough to minW so that q * p₀ / (minW - w₁) > M.
  let δ : ℝ := min (fw.minW / 2) (paramQ μ s2 * fw.prob ω₀ / (M + 1))
  have hMpos : 0 < M := by unfold M; positivity
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  let w₁ : ℝ := fw.minW - δ
  have hw₁_pos : 0 < w₁ := by
    have : δ ≤ fw.minW / 2 := min_le_left _ _
    linarith
  have hw₁_lt : w₁ < fw.minW := by linarith
  have hneg : dphiW fw μ s2 w₁ < 0 := by
    unfold dphiW
    have hsplit : ∑ ω, fw.prob ω * (paramP μ s2 * paramB μ s2 / (fw.W ω + w₁ * paramB μ s2) -
        paramQ μ s2 / (fw.W ω - w₁)) =
      (∑ ω, fw.prob ω * (paramP μ s2 * paramB μ s2 / (fw.W ω + w₁ * paramB μ s2))) -
      (∑ ω, fw.prob ω * (paramQ μ s2 / (fw.W ω - w₁))) := by
      rw [← Finset.sum_sub_distrib]
      congr 1; ext ω; ring
    rw [hsplit]
    have hpos_ub : ∑ ω, fw.prob ω * (paramP μ s2 * paramB μ s2 / (fw.W ω + w₁ * paramB μ s2)) ≤ M := by
      calc ∑ ω, fw.prob ω * (paramP μ s2 * paramB μ s2 / (fw.W ω + w₁ * paramB μ s2))
          ≤ ∑ ω, fw.prob ω * M := by
            apply Finset.sum_le_sum; intro ω _
            apply mul_le_mul_of_nonneg_left _ (fw.prob_nonneg ω)
            apply div_le_div_of_nonneg_left (by positivity) hm
            nlinarith [fw.minW_le ω]
        _ = (∑ ω, fw.prob ω) * M := by rw [← Finset.sum_mul]
        _ = M := by rw [fw.prob_sum, one_mul]
    have hneg_lb : M < ∑ ω, fw.prob ω * (paramQ μ s2 / (fw.W ω - w₁)) := by
      have hterm : fw.prob ω₀ * (paramQ μ s2 / (fw.W ω₀ - w₁)) ≤
          ∑ ω, fw.prob ω * (paramQ μ s2 / (fw.W ω - w₁)) :=
        Finset.single_le_sum
          (fun ω _ => mul_nonneg (fw.prob_nonneg ω)
            (div_nonneg (le_of_lt hq) (by linarith [fw.minW_le ω])))
          (Finset.mem_univ ω₀)
      have hbound : M < fw.prob ω₀ * (paramQ μ s2 / (fw.W ω₀ - w₁)) := by
        rw [hW₀]
        have hsub : fw.minW - w₁ = δ := by ring
        rw [hsub]
        have hδle : δ ≤ paramQ μ s2 * fw.prob ω₀ / (M + 1) := min_le_right _ _
        have h1 : M + 1 ≤ paramQ μ s2 * fw.prob ω₀ / δ := by
          rw [le_div_iff₀ hδpos]
          have := (le_div_iff₀ (show (0 : ℝ) < M + 1 by linarith)).mp hδle
          linarith
        have h2 : fw.prob ω₀ * (paramQ μ s2 / δ) = paramQ μ s2 * fw.prob ω₀ / δ := by ring
        linarith
      linarith
    linarith
  have hcont : ContinuousOn (fun w => dphiW fw μ s2 w) (Icc 0 w₁) := by
    intro w hw
    unfold dphiW
    have hterm : ∀ ω, ContinuousAt (fun y => fw.prob ω *
        (paramP μ s2 * paramB μ s2 / (fw.W ω + y * paramB μ s2) -
         paramQ μ s2 / (fw.W ω - y))) w := by
      intro ω
      have hA : fw.W ω + w * paramB μ s2 ≠ 0 := by nlinarith [fw.W_pos ω, hw.1]
      have hB : fw.W ω - w ≠ 0 := by linarith [fw.minW_le ω, hw.2]
      exact (continuousAt_const.mul
        ((continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) hA).sub
         (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hB)))
    have hsum : ContinuousAt (fun y => ∑ ω : Ω, fw.prob ω *
        (paramP μ s2 * paramB μ s2 / (fw.W ω + y * paramB μ s2) -
         paramQ μ s2 / (fw.W ω - y))) w := by
      classical
      refine Finset.induction_on (Finset.univ : Finset Ω) (by simpa using continuousAt_const) ?_
      intro a s ha ih
      simpa only [Finset.sum_insert ha] using (hterm a).fun_add ih
    exact hsum.continuousWithinAt
  have h0pos : 0 < dphiW fw μ s2 0 := dphiW_zero_pos fw hμ hs
  have hmem : (0 : ℝ) ∈ Icc (dphiW fw μ s2 w₁) (dphiW fw μ s2 0) :=
    ⟨le_of_lt hneg, le_of_lt h0pos⟩
  obtain ⟨ws, hws_Icc, hws_eq⟩ := intermediate_value_Icc' (le_of_lt hw₁_pos) hcont hmem
  have hws0 : ws ≠ 0 := by rintro rfl; linarith
  exact ⟨ws, ⟨lt_of_le_of_ne hws_Icc.1 (Ne.symm hws0), lt_of_le_of_lt hws_Icc.2 hw₁_lt⟩, hws_eq⟩

/-! ## Section 6: Exact positive partial derivatives of `phi` in `s²` and `μ` -/

/-- Exact FOC identity: `μ(1 + x) * E[t / (1 + t)] = E[t² / (1 + t)]`,
where `t ω = ws * (1 + b) / (W ω - ws)`. -/
lemma foc_t_identity {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    {μ s2 ws : ℝ} (hμ : 0 < μ) (hs : 0 < s2) (hws : ws ∈ Ioo 0 fw.minW)
    (hfoc : dphiW fw μ s2 ws = 0) :
    let x := paramX μ s2
    let b := paramB μ s2
    let t := fun ω => ws * (1 + b) / (fw.W ω - ws)
    μ * (1 + x) * (∑ ω, fw.prob ω * (t ω / (1 + t ω))) =
      ∑ ω, fw.prob ω * (t ω ^ 2 / (1 + t ω)) := by
  intro x b t
  have hx := paramX_pos hμ hs
  have hq := paramQ_pos hμ hs
  have hb := paramB_pos hμ hs
  have hpb := param_pb_eq_q_mul hμ hs
  have hws_pos := hws.1
  have h1b_pos : 0 < 1 + b := by linarith
  have hfactor : ∀ ω, fw.prob ω * (paramP μ s2 * b / (fw.W ω + ws * b) - paramQ μ s2 / (fw.W ω - ws)) =
      (paramQ μ s2 / (ws * (1 + b))) *
        (fw.prob ω * (μ * (1 + x) * (t ω / (1 + t ω)) - t ω ^ 2 / (1 + t ω))) := by
    intro ω
    have hWm : 0 < fw.W ω - ws := by linarith [fw.minW_le ω, hws.2]
    have hWp : 0 < fw.W ω + ws * b := by nlinarith [fw.W_pos ω]
    have ht_eq : 1 + t ω = (fw.W ω + ws * b) / (fw.W ω - ws) := by
      dsimp only [t]; field_simp; ring
    have ht1 : t ω / (1 + t ω) = ws * (1 + b) / (fw.W ω + ws * b) := by
      rw [ht_eq]; dsimp only [t]; field_simp
    have ht2 : t ω ^ 2 / (1 + t ω) = t ω - t ω / (1 + t ω) := by
      have htpos : 0 < 1 + t ω := by rw [ht_eq]; positivity
      field_simp; ring
    rw [ht2, ht1]
    dsimp only [t]
    change fw.prob ω * (paramP μ s2 * b / (fw.W ω + ws * b) - paramQ μ s2 / (fw.W ω - ws)) =
      (paramQ μ s2 / (ws * (1 + b))) *
        (fw.prob ω * (μ * (1 + x) * (ws * (1 + b) / (fw.W ω + ws * b)) -
          (ws * (1 + b) / (fw.W ω - ws) - ws * (1 + b) / (fw.W ω + ws * b))))
    rw [show paramP μ s2 * b = paramQ μ s2 * (1 + μ * (1 + x)) from hpb]
    field_simp
    ring
  unfold dphiW at hfoc
  have hfoc' : ∑ ω, (paramQ μ s2 / (ws * (1 + b))) *
      (fw.prob ω * (μ * (1 + x) * (t ω / (1 + t ω)) - t ω ^ 2 / (1 + t ω))) = 0 := by
    rw [← hfoc]; congr 1; ext ω; exact (hfactor ω).symm
  rw [← Finset.mul_sum] at hfoc'
  have hcpos : paramQ μ s2 / (ws * (1 + b)) ≠ 0 := by positivity
  have hsum0 := (mul_eq_zero.mp hfoc').resolve_left hcpos
  have hsplit : ∑ ω, fw.prob ω * (μ * (1 + x) * (t ω / (1 + t ω)) - t ω ^ 2 / (1 + t ω)) =
      μ * (1 + x) * (∑ ω, fw.prob ω * (t ω / (1 + t ω))) -
      ∑ ω, fw.prob ω * (t ω ^ 2 / (1 + t ω)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; ext ω; ring
  linarith

/-- Derivative of `u ↦ phi fw μ u w` with respect to `s²` at fixed `μ` and `w = ws` is strictly positive. -/
lemma hasDerivAt_phi_s2_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    {μ s2 ws : ℝ} (hμ : 0 < μ) (hs : 0 < s2) (hws : ws ∈ Ioo 0 fw.minW) :
    ∃ d > 0, HasDerivAt (fun u => phi fw μ u ws) d s2 := by
  let x := paramX μ s2
  let b := paramB μ s2
  let t := fun ω => ws * (1 + b) / (fw.W ω - ws)
  let dx : ℝ := ((1 + μ) / μ) ^ 2
  let d : ℝ := (dx / (1 + x) ^ 2) * ∑ ω, fw.prob ω * (Real.log (1 + t ω) - t ω / (1 + t ω))
  have hx : 0 < x := paramX_pos hμ hs
  have hdx : 0 < dx := by unfold dx; positivity
  have hd_pos : 0 < d := by
    unfold d
    apply mul_pos (by positivity)
    have ⟨ω, hω⟩ : ∃ ω : Ω, 0 < fw.prob ω := by
      by_contra h; push Not at h
      have hs0 : ∑ ω : Ω, fw.prob ω = 0 :=
        Finset.sum_eq_zero (fun ω _ => le_antisymm (h ω) (fw.prob_nonneg ω))
      linarith [fw.prob_sum]
    have ht_pos : ∀ ω, 0 < t ω := by
      intro ω
      have hWm : 0 < fw.W ω - ws := by linarith [fw.minW_le ω, hws.2]
      have hb : 0 < b := paramB_pos hμ hs
      exact div_pos (by nlinarith [hws.1]) hWm
    exact Finset.sum_pos'
      (fun ω _ => mul_nonneg (fw.prob_nonneg ω) (le_of_lt (log_one_add_sub_div_pos (ht_pos ω))))
      ⟨ω, Finset.mem_univ ω, mul_pos hω (log_one_add_sub_div_pos (ht_pos ω))⟩
  refine ⟨d, hd_pos, ?_⟩
  have hX : HasDerivAt (fun u => paramX μ u) dx s2 := by
    unfold paramX dx
    simpa using (hasDerivAt_id s2).mul_const (((1 + μ) / μ) ^ 2)
  have h1x : 1 + x ≠ 0 := by linarith
  have hP : HasDerivAt (fun u => paramP μ u) (dx / (1 + x) ^ 2) s2 := by
    unfold paramP
    have hden : HasDerivAt (fun u => 1 + paramX μ u) dx s2 := by
      simpa using (hasDerivAt_const s2 (1 : ℝ)).fun_add hX
    have hd := hX.fun_div hden h1x
    have heq : (dx * (1 + x) - x * dx) / (1 + x) ^ 2 = dx / (1 + x) ^ 2 := by field_simp; ring
    rwa [heq] at hd
  have hQ : HasDerivAt (fun u => paramQ μ u) (-dx / (1 + x) ^ 2) s2 := by
    unfold paramQ
    have hden : HasDerivAt (fun u => 1 + paramX μ u) dx s2 := by
      simpa using (hasDerivAt_const s2 (1 : ℝ)).fun_add hX
    have hd := (hasDerivAt_const s2 (1 : ℝ)).fun_div hden h1x
    have heq : (0 * (1 + x) - 1 * dx) / (1 + x) ^ 2 = -dx / (1 + x) ^ 2 := by field_simp; ring
    rwa [heq] at hd
  have hB : HasDerivAt (fun u => paramB μ u) (-(1 + μ) * dx / x ^ 2) s2 := by
    unfold paramB
    have hdiv := (hasDerivAt_const s2 (1 + μ)).fun_div hX (ne_of_gt hx)
    have hd := (hasDerivAt_const s2 μ).fun_add hdiv
    have heq : 0 + (0 * x - (1 + μ) * dx) / x ^ 2 = -(1 + μ) * dx / x ^ 2 := by field_simp; ring
    rwa [heq] at hd
  have hsum : HasDerivAt (fun u => phi fw μ u ws)
      (∑ ω, fw.prob ω *
        ((dx / (1 + x) ^ 2) * Real.log (fw.W ω + ws * b) +
         paramP μ s2 * (ws * (-(1 + μ) * dx / x ^ 2) / (fw.W ω + ws * b)) +
         (-dx / (1 + x) ^ 2) * Real.log (fw.W ω - ws))) s2 := by
    unfold phi
    apply HasDerivAt.fun_sum
    intro ω _
    have hWm : 0 < fw.W ω - ws := by linarith [fw.minW_le ω, hws.2]
    have hWp : 0 < fw.W ω + ws * b := by nlinarith [fw.W_pos ω, hws.1, paramB_pos hμ hs]
    have hlog1 : HasDerivAt (fun u => Real.log (fw.W ω + ws * paramB μ u))
        (ws * (-(1 + μ) * dx / x ^ 2) / (fw.W ω + ws * b)) s2 := by
      have ha : HasDerivAt (fun u => fw.W ω + ws * paramB μ u) (ws * (-(1 + μ) * dx / x ^ 2)) s2 := by
        simpa using (hasDerivAt_const s2 (fw.W ω)).fun_add (hB.const_mul ws)
      exact ha.log (ne_of_gt hWp)
    have hterm1 := hP.mul hlog1
    have hterm2 := hQ.mul_const (Real.log (fw.W ω - ws))
    exact (hterm1.fun_add hterm2).const_mul (fw.prob ω)
  convert hsum using 1
  unfold d
  rw [Finset.mul_sum]
  congr 1; ext ω
  have hWm : 0 < fw.W ω - ws := by linarith [fw.minW_le ω, hws.2]
  have hWp : 0 < fw.W ω + ws * b := by nlinarith [fw.W_pos ω, hws.1, paramB_pos hμ hs]
  have ht_eq : 1 + t ω = (fw.W ω + ws * b) / (fw.W ω - ws) := by
    dsimp only [t]; field_simp; ring
  have ht1 : t ω / (1 + t ω) = ws * (1 + b) / (fw.W ω + ws * b) := by
    rw [ht_eq]; dsimp only [t]; field_simp
  rw [ht1, ht_eq, Real.log_div (ne_of_gt hWp) (ne_of_gt hWm)]
  have hpb_x : paramP μ s2 * (-(1 + μ) * dx / x ^ 2) = -(dx / (1 + x) ^ 2) * (1 + b) := by
    change (x / (1 + x)) * (-(1 + μ) * dx / x ^ 2) = -(dx / (1 + x) ^ 2) * (1 + (μ + (1 + μ) / x))
    field_simp; ring
  calc (dx / (1 + x) ^ 2) * (fw.prob ω * (Real.log (fw.W ω + ws * b) - Real.log (fw.W ω - ws) -
        ws * (1 + b) / (fw.W ω + ws * b)))
      = fw.prob ω * ((dx / (1 + x) ^ 2) * Real.log (fw.W ω + ws * b) +
          (-(dx / (1 + x) ^ 2) * (1 + b)) * ws / (fw.W ω + ws * b) +
          (-dx / (1 + x) ^ 2) * Real.log (fw.W ω - ws)) := by ring
    _ = fw.prob ω * ((dx / (1 + x) ^ 2) * Real.log (fw.W ω + ws * b) +
          paramP μ s2 * (ws * (-(1 + μ) * dx / x ^ 2) / (fw.W ω + ws * b)) +
          (-dx / (1 + x) ^ 2) * Real.log (fw.W ω - ws)) := by rw [← hpb_x]; ring

/-- Derivative of `u ↦ phi fw u s2 ws` with respect to `μ` at fixed `s²` and `w = ws`
(where `ws` satisfies the FOC at `(μ, s²)`) is strictly positive. -/
lemma hasDerivAt_phi_mu_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    {μ s2 ws : ℝ} (hμ : 0 < μ) (hs : 0 < s2) (hws : ws ∈ Ioo 0 fw.minW)
    (hfoc : dphiW fw μ s2 ws = 0) :
    ∃ d > 0, HasDerivAt (fun u => phi fw u s2 ws) d μ := by
  let x := paramX μ s2
  let b := paramB μ s2
  let t := fun ω => ws * (1 + b) / (fw.W ω - ws)
  let dx : ℝ := -2 * x / (μ * (1 + μ))
  let d : ℝ := (x / (μ * (1 + μ) * (1 + x) ^ 2)) *
    ∑ ω, fw.prob ω * ((t ω ^ 2 + 2 * t ω) / (1 + t ω) - 2 * Real.log (1 + t ω))
  have hx : 0 < x := paramX_pos hμ hs
  have h1x : 1 + x ≠ 0 := by linarith
  have h1μ : 1 + μ ≠ 0 := by linarith
  have ht_pos : ∀ ω, 0 < t ω := by
    intro ω
    have hWm : 0 < fw.W ω - ws := by linarith [fw.minW_le ω, hws.2]
    have hb : 0 < b := paramB_pos hμ hs
    exact div_pos (by nlinarith [hws.1]) hWm
  have hd_pos : 0 < d := by
    unfold d
    apply mul_pos (by positivity)
    have ⟨ω, hω⟩ : ∃ ω : Ω, 0 < fw.prob ω := by
      by_contra h; push Not at h
      have hs0 : ∑ ω : Ω, fw.prob ω = 0 :=
        Finset.sum_eq_zero (fun ω _ => le_antisymm (h ω) (fw.prob_nonneg ω))
      linarith [fw.prob_sum]
    exact Finset.sum_pos'
      (fun ω _ => mul_nonneg (fw.prob_nonneg ω) (le_of_lt (quad_sub_two_log_pos (ht_pos ω))))
      ⟨ω, Finset.mem_univ ω, mul_pos hω (quad_sub_two_log_pos (ht_pos ω))⟩
  refine ⟨d, hd_pos, ?_⟩
  have hX : HasDerivAt (fun u => paramX u s2) dx μ := by
    unfold paramX dx
    have hnum : HasDerivAt (fun u : ℝ => 1 + u) 1 μ := by
      simpa using (hasDerivAt_const μ (1 : ℝ)).fun_add (hasDerivAt_id μ)
    have hq : HasDerivAt (fun u => (1 + u) / u) (-1 / μ ^ 2) μ := by
      have hd := hnum.fun_div (hasDerivAt_id μ) (ne_of_gt hμ)
      have heq : (1 * μ - (1 + μ) * 1) / μ ^ 2 = -1 / μ ^ 2 := by field_simp; ring
      simpa only [id_eq, heq] using hd
    have hsq := (hq.pow 2).const_mul s2
    have heq : s2 * (↑(2 : ℕ) * ((1 + μ) / μ) ^ (2 - 1) * (-1 / μ ^ 2)) =
        -2 * (s2 * ((1 + μ) / μ) ^ 2) / (μ * (1 + μ)) := by
      push_cast; field_simp
    rwa [heq] at hsq
  have hP : HasDerivAt (fun u => paramP u s2) (dx / (1 + x) ^ 2) μ := by
    unfold paramP
    have hden : HasDerivAt (fun u => 1 + paramX u s2) dx μ := by
      simpa using (hasDerivAt_const μ (1 : ℝ)).fun_add hX
    have hd := hX.fun_div hden h1x
    have heq : (dx * (1 + x) - x * dx) / (1 + x) ^ 2 = dx / (1 + x) ^ 2 := by field_simp; ring
    rwa [heq] at hd
  have hQ : HasDerivAt (fun u => paramQ u s2) (-dx / (1 + x) ^ 2) μ := by
    unfold paramQ
    have hden : HasDerivAt (fun u => 1 + paramX u s2) dx μ := by
      simpa using (hasDerivAt_const μ (1 : ℝ)).fun_add hX
    have hd := (hasDerivAt_const μ (1 : ℝ)).fun_div hden h1x
    have heq : (0 * (1 + x) - 1 * dx) / (1 + x) ^ 2 = -dx / (1 + x) ^ 2 := by field_simp; ring
    rwa [heq] at hd
  let db : ℝ := (1 + x) / x - (1 + μ) * dx / x ^ 2
  have hB : HasDerivAt (fun u => paramB u s2) db μ := by
    unfold paramB db
    have hnum : HasDerivAt (fun u : ℝ => 1 + u) 1 μ := by
      simpa using (hasDerivAt_const μ (1 : ℝ)).fun_add (hasDerivAt_id μ)
    have hdiv := hnum.fun_div hX (ne_of_gt hx)
    have hd := (hasDerivAt_id μ).fun_add hdiv
    have heq : 1 + (1 * x - (1 + μ) * dx) / x ^ 2 = (1 + x) / x - (1 + μ) * dx / x ^ 2 := by
      field_simp; ring
    rwa [heq] at hd
  have hsum : HasDerivAt (fun u => phi fw u s2 ws)
      (∑ ω, fw.prob ω *
        ((dx / (1 + x) ^ 2) * Real.log (fw.W ω + ws * b) +
         paramP μ s2 * (ws * db / (fw.W ω + ws * b)) +
         (-dx / (1 + x) ^ 2) * Real.log (fw.W ω - ws))) μ := by
    unfold phi
    apply HasDerivAt.fun_sum
    intro ω _
    have hWm : 0 < fw.W ω - ws := by linarith [fw.minW_le ω, hws.2]
    have hWp : 0 < fw.W ω + ws * b := by nlinarith [fw.W_pos ω, hws.1, paramB_pos hμ hs]
    have hlog1 : HasDerivAt (fun u => Real.log (fw.W ω + ws * paramB u s2))
        (ws * db / (fw.W ω + ws * b)) μ := by
      have ha : HasDerivAt (fun u => fw.W ω + ws * paramB u s2) (ws * db) μ := by
        simpa using (hasDerivAt_const μ (fw.W ω)).fun_add (hB.const_mul ws)
      exact ha.log (ne_of_gt hWp)
    have hterm1 := hP.mul hlog1
    have hterm2 := hQ.mul_const (Real.log (fw.W ω - ws))
    exact (hterm1.fun_add hterm2).const_mul (fw.prob ω)
  convert hsum using 1
  -- Rewrite the derivative sum in terms of t ω and apply foc_t_identity.
  have hrewrite : ∑ ω, fw.prob ω *
        ((dx / (1 + x) ^ 2) * Real.log (fw.W ω + ws * b) +
         paramP μ s2 * (ws * db / (fw.W ω + ws * b)) +
         (-dx / (1 + x) ^ 2) * Real.log (fw.W ω - ws)) =
      (x / (μ * (1 + μ) * (1 + x) ^ 2)) *
        (μ * (1 + x) * (∑ ω, fw.prob ω * (t ω / (1 + t ω))) +
         2 * (∑ ω, fw.prob ω * (t ω / (1 + t ω))) -
         2 * (∑ ω, fw.prob ω * Real.log (1 + t ω))) := by
    have hrhs_eq :
        μ * (1 + x) * (∑ ω, fw.prob ω * (t ω / (1 + t ω))) +
        2 * (∑ ω, fw.prob ω * (t ω / (1 + t ω))) -
        2 * (∑ ω, fw.prob ω * Real.log (1 + t ω)) =
      ∑ ω, fw.prob ω * ((μ * (1 + x) + 2) * (t ω / (1 + t ω)) - 2 * Real.log (1 + t ω)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1; ext ω; ring
    rw [hrhs_eq, Finset.mul_sum]
    congr 1; ext ω
    have hWm : 0 < fw.W ω - ws := by linarith [fw.minW_le ω, hws.2]
    have hWp : 0 < fw.W ω + ws * b := by nlinarith [fw.W_pos ω, hws.1, paramB_pos hμ hs]
    have ht_eq : 1 + t ω = (fw.W ω + ws * b) / (fw.W ω - ws) := by
      dsimp only [t]; field_simp; ring
    have ht1 : t ω / (1 + t ω) = ws * (1 + b) / (fw.W ω + ws * b) := by
      rw [ht_eq]; dsimp only [t]; field_simp
    rw [ht1, ht_eq, Real.log_div (ne_of_gt hWp) (ne_of_gt hWm)]
    have hcoef1 : paramP μ s2 * ws * db =
        (x / (μ * (1 + μ) * (1 + x) ^ 2)) * (μ * (1 + x) + 2) * (ws * (1 + b)) := by
      change (x / (1 + x)) * ws * ((1 + x) / x - (1 + μ) * (-2 * x / (μ * (1 + μ))) / x ^ 2) =
        (x / (μ * (1 + μ) * (1 + x) ^ 2)) * (μ * (1 + x) + 2) * (ws * (1 + (μ + (1 + μ) / x)))
      field_simp; ring
    have hcoef2 : dx / (1 + x) ^ 2 = -2 * (x / (μ * (1 + μ) * (1 + x) ^ 2)) := by
      unfold dx; field_simp
    calc fw.prob ω * ((dx / (1 + x) ^ 2) * Real.log (fw.W ω + ws * b) +
            paramP μ s2 * (ws * db / (fw.W ω + ws * b)) +
            (-dx / (1 + x) ^ 2) * Real.log (fw.W ω - ws))
        = fw.prob ω * ((dx / (1 + x) ^ 2) * (Real.log (fw.W ω + ws * b) - Real.log (fw.W ω - ws)) +
            (paramP μ s2 * ws * db) / (fw.W ω + ws * b)) := by ring
      _ = (x / (μ * (1 + μ) * (1 + x) ^ 2)) *
            (fw.prob ω * ((μ * (1 + x) + 2) * (ws * (1 + b) / (fw.W ω + ws * b)) -
              2 * (Real.log (fw.W ω + ws * b) - Real.log (fw.W ω - ws)))) := by
          rw [hcoef1, hcoef2]; ring
  rw [hrewrite, foc_t_identity fw hμ hs hws hfoc]
  unfold d
  congr 1
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; ext ω
  have h1 : fw.prob ω * (t ω ^ 2 / (1 + t ω)) + 2 * (fw.prob ω * (t ω / (1 + t ω))) -
      2 * (fw.prob ω * Real.log (1 + t ω)) =
    fw.prob ω * ((t ω ^ 2 + 2 * t ω) / (1 + t ω) - 2 * Real.log (1 + t ω)) := by
    generalize t ω = z; ring
  exact h1.symm

/-! ## Section 7: Continuity of `Phi` along compact parameter segments and strict monotonicity -/

/-- Value of `Phi` equals `phi` at the unique optimal stake `ws`. -/
lemma Phi_eq_of_dphiW_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    {μ s2 ws : ℝ} (hμ : 0 < μ) (hs : 0 < s2) (hws : ws ∈ Ioo 0 fw.minW)
    (hfoc : dphiW fw μ s2 ws = 0) :
    Phi fw μ s2 = phi fw μ s2 ws := by
  unfold Phi
  have hmax := isMaxOn_of_dphiW_zero fw hμ hs hws hfoc
  have hws_mem : ws ∈ Ico 0 fw.minW := ⟨le_of_lt hws.1, hws.2⟩
  have hne : (phi fw μ s2 '' Ico 0 fw.minW).Nonempty := ⟨phi fw μ s2 ws, ws, hws_mem, rfl⟩
  have hbdd : BddAbove (phi fw μ s2 '' Ico 0 fw.minW) :=
    ⟨phi fw μ s2 ws, by rintro _ ⟨w, hw, rfl⟩; exact hmax w hw⟩
  apply le_antisymm
  · exact csSup_le hne (by rintro _ ⟨w, hw, rfl⟩; exact hmax w hw)
  · exact le_csSup hbdd ⟨ws, hws_mem, rfl⟩

/-- General helper: given a continuous curve `(γ₁, γ₂) : [a, b] → (0, ∞)²`,
there is a compact subinterval `[0, m - η]` containing the optimal stake for all `u ∈ [a, b]`,
so `u ↦ Phi fw (γ₁ u) (γ₂ u)` is continuous on `[a, b]`. -/
lemma continuousOn_Phi_curve {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    (hmin_pos : ∃ ω₀ : Ω, fw.W ω₀ = fw.minW ∧ 0 < fw.prob ω₀)
    {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ → ℝ}
    (hc1 : ContinuousOn γ₁ (Icc a b)) (hc2 : ContinuousOn γ₂ (Icc a b))
    (hp1 : ∀ u ∈ Icc a b, 0 < γ₁ u) (hp2 : ∀ u ∈ Icc a b, 0 < γ₂ u) :
    ContinuousOn (fun u => Phi fw (γ₁ u) (γ₂ u)) (Icc a b) := by
  have ⟨ω₀, hW₀, hp₀⟩ := hmin_pos
  have hm := fw.minW_pos
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  have hX : ContinuousOn (fun u => paramX (γ₁ u) (γ₂ u)) (Icc a b) := by
    unfold paramX
    exact hc2.mul (((continuousOn_const.add hc1).div hc1 (fun u hu => ne_of_gt (hp1 u hu))).pow 2)
  have hcP : ContinuousOn (fun u => paramP (γ₁ u) (γ₂ u)) (Icc a b) := by
    unfold paramP
    exact hX.div (continuousOn_const.add hX) (fun u hu => by
      exact ne_of_gt (show 0 < 1 + paramX (γ₁ u) (γ₂ u) by linarith [paramX_pos (hp1 u hu) (hp2 u hu)]))
  have hcQ : ContinuousOn (fun u => paramQ (γ₁ u) (γ₂ u)) (Icc a b) := by
    unfold paramQ
    exact continuousOn_const.div (continuousOn_const.add hX) (fun u hu => by
      exact ne_of_gt (show 0 < 1 + paramX (γ₁ u) (γ₂ u) by linarith [paramX_pos (hp1 u hu) (hp2 u hu)]))
  have hcB : ContinuousOn (fun u => paramB (γ₁ u) (γ₂ u)) (Icc a b) := by
    unfold paramB
    exact hc1.add ((continuousOn_const.add hc1).div hX (fun u hu => ne_of_gt (paramX_pos (hp1 u hu) (hp2 u hu))))
  -- Uniform lower bound on Q and upper bound on P*B / minW on the compact interval [a, b].
  obtain ⟨uq, huq_mem, huq_min⟩ := isCompact_Icc.exists_isMinOn hne hcQ
  obtain ⟨um, hum_mem, hum_max⟩ := isCompact_Icc.exists_isMaxOn hne
    ((hcP.mul hcB).div_const fw.minW)
  let qmin : ℝ := paramQ (γ₁ uq) (γ₂ uq)
  let Mmax : ℝ := paramP (γ₁ um) (γ₂ um) * paramB (γ₁ um) (γ₂ um) / fw.minW
  have hqmin_pos : 0 < qmin := paramQ_pos (hp1 uq huq_mem) (hp2 uq huq_mem)
  have hMmax_pos : 0 < Mmax := by
    unfold Mmax
    have hp := paramP_pos (hp1 um hum_mem) (hp2 um hum_mem)
    have hb := paramB_pos (hp1 um hum_mem) (hp2 um hum_mem)
    positivity
  let δ : ℝ := min (fw.minW / 2) (qmin * fw.prob ω₀ / (Mmax + 1))
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  let w₁ : ℝ := fw.minW - δ
  have hw₁_pos : 0 < w₁ := by have : δ ≤ fw.minW / 2 := min_le_left _ _; linarith
  have hw₁_lt : w₁ < fw.minW := by linarith
  -- For every u ∈ [a, b], dphiW (γ₁ u) (γ₂ u) w₁ < 0, so the unique maximizer lies in [0, w₁].
  have hneg_all : ∀ u ∈ Icc a b, dphiW fw (γ₁ u) (γ₂ u) w₁ < 0 := by
    intro u hu
    have hq_ge : qmin ≤ paramQ (γ₁ u) (γ₂ u) := huq_min hu
    have hM_le : paramP (γ₁ u) (γ₂ u) * paramB (γ₁ u) (γ₂ u) / fw.minW ≤ Mmax := hum_max hu
    have hp := paramP_pos (hp1 u hu) (hp2 u hu)
    have hq := paramQ_pos (hp1 u hu) (hp2 u hu)
    have hb := paramB_pos (hp1 u hu) (hp2 u hu)
    unfold dphiW
    have hsplit : ∑ ω, fw.prob ω * (paramP (γ₁ u) (γ₂ u) * paramB (γ₁ u) (γ₂ u) /
          (fw.W ω + w₁ * paramB (γ₁ u) (γ₂ u)) -
        paramQ (γ₁ u) (γ₂ u) / (fw.W ω - w₁)) =
      (∑ ω, fw.prob ω * (paramP (γ₁ u) (γ₂ u) * paramB (γ₁ u) (γ₂ u) /
          (fw.W ω + w₁ * paramB (γ₁ u) (γ₂ u)))) -
      (∑ ω, fw.prob ω * (paramQ (γ₁ u) (γ₂ u) / (fw.W ω - w₁))) := by
      rw [← Finset.sum_sub_distrib]; congr 1; ext ω; ring
    rw [hsplit]
    have hpos_ub : ∑ ω, fw.prob ω * (paramP (γ₁ u) (γ₂ u) * paramB (γ₁ u) (γ₂ u) /
        (fw.W ω + w₁ * paramB (γ₁ u) (γ₂ u))) ≤ Mmax := by
      calc ∑ ω, fw.prob ω * (paramP (γ₁ u) (γ₂ u) * paramB (γ₁ u) (γ₂ u) /
              (fw.W ω + w₁ * paramB (γ₁ u) (γ₂ u)))
          ≤ ∑ ω, fw.prob ω * Mmax := by
            apply Finset.sum_le_sum; intro ω _
            apply mul_le_mul_of_nonneg_left _ (fw.prob_nonneg ω)
            refine le_trans ?_ hM_le
            apply div_le_div_of_nonneg_left (by positivity) hm
            nlinarith [fw.minW_le ω]
        _ = (∑ ω, fw.prob ω) * Mmax := by rw [← Finset.sum_mul]
        _ = Mmax := by rw [fw.prob_sum, one_mul]
    have hneg_lb : Mmax < ∑ ω, fw.prob ω * (paramQ (γ₁ u) (γ₂ u) / (fw.W ω - w₁)) := by
      have hterm := Finset.single_le_sum
        (f := fun ω => fw.prob ω * (paramQ (γ₁ u) (γ₂ u) / (fw.W ω - w₁)))
        (fun ω _ => mul_nonneg (fw.prob_nonneg ω)
          (div_nonneg (le_of_lt hq) (by linarith [fw.minW_le ω])))
        (Finset.mem_univ ω₀)
      have hbound : Mmax < fw.prob ω₀ * (paramQ (γ₁ u) (γ₂ u) / (fw.W ω₀ - w₁)) := by
        rw [hW₀, show fw.minW - w₁ = δ by ring]
        have hδle : δ ≤ qmin * fw.prob ω₀ / (Mmax + 1) := min_le_right _ _
        have h1 : Mmax + 1 ≤ qmin * fw.prob ω₀ / δ := by
          rw [le_div_iff₀ hδpos]
          have := (le_div_iff₀ (show (0 : ℝ) < Mmax + 1 by linarith)).mp hδle
          linarith
        have h2 : qmin * fw.prob ω₀ / δ ≤ fw.prob ω₀ * (paramQ (γ₁ u) (γ₂ u) / δ) := by
          have : qmin * fw.prob ω₀ / δ = fw.prob ω₀ * (qmin / δ) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq_ge (le_of_lt hδpos))
            (le_of_lt hp₀)
        linarith
      linarith
    linarith
  -- Uniform continuity of (u, w) ↦ phi fw (γ₁ u) (γ₂ u) w on the compact rectangle [a, b] × [0, w₁].
  have hcont_joint : ContinuousOn (fun p : ℝ × ℝ => phi fw (γ₁ p.1) (γ₂ p.1) p.2)
      (Icc a b ×ˢ Icc 0 w₁) := by
    unfold phi
    have hterm : ∀ ω : Ω, ContinuousOn (fun p : ℝ × ℝ =>
        fw.prob ω * (paramP (γ₁ p.1) (γ₂ p.1) * Real.log (fw.W ω + p.2 * paramB (γ₁ p.1) (γ₂ p.1)) +
                     paramQ (γ₁ p.1) (γ₂ p.1) * Real.log (fw.W ω - p.2)))
        (Icc a b ×ˢ Icc 0 w₁) := by
      intro ω
      have hP' : ContinuousOn (fun p : ℝ × ℝ => paramP (γ₁ p.1) (γ₂ p.1)) (Icc a b ×ˢ Icc 0 w₁) :=
        hcP.comp continuousOn_fst (fun _ hp => hp.1)
      have hQ' : ContinuousOn (fun p : ℝ × ℝ => paramQ (γ₁ p.1) (γ₂ p.1)) (Icc a b ×ˢ Icc 0 w₁) :=
        hcQ.comp continuousOn_fst (fun _ hp => hp.1)
      have hB' : ContinuousOn (fun p : ℝ × ℝ => paramB (γ₁ p.1) (γ₂ p.1)) (Icc a b ×ˢ Icc 0 w₁) :=
        hcB.comp continuousOn_fst (fun _ hp => hp.1)
      have hlog1 : ContinuousOn (fun p : ℝ × ℝ =>
          Real.log (fw.W ω + p.2 * paramB (γ₁ p.1) (γ₂ p.1))) (Icc a b ×ˢ Icc 0 w₁) := by
        apply ContinuousOn.log (continuousOn_const.add (continuousOn_snd.mul hB'))
        intro p hp
        dsimp only [Pi.add_apply, Pi.mul_apply]
        have hb := paramB_pos (hp1 p.1 hp.1) (hp2 p.1 hp.1)
        exact ne_of_gt (by nlinarith [fw.W_pos ω, hp.2.1])
      have hlog2 : ContinuousOn (fun p : ℝ × ℝ => Real.log (fw.W ω - p.2))
          (Icc a b ×ˢ Icc 0 w₁) := by
        apply ContinuousOn.log (continuousOn_const.sub continuousOn_snd)
        intro p hp
        dsimp only [Pi.sub_apply]
        exact ne_of_gt (by linarith [fw.minW_le ω, hp.2.2])
      exact continuousOn_const.mul ((hP'.mul hlog1).add (hQ'.mul hlog2))
    classical
    refine Finset.induction_on (Finset.univ : Finset Ω) (by simpa using continuousOn_const) ?_
    intro x s hx ih
    simpa only [Finset.sum_insert hx] using (hterm x).fun_add ih
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => phi fw (γ₁ p.1) (γ₂ p.1) p.2)
      (Icc a b ×ˢ Icc 0 w₁) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont_joint
  -- Deduce continuity of Phi along the curve via ε-δ uniform continuity.
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  obtain ⟨δ', hδ', hmod⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ', hδ', fun v hv hdist => ?_⟩
  obtain ⟨wu, hwu, hfu⟩ := exists_opt_stake fw hmin_pos (hp1 u hu) (hp2 u hu)
  obtain ⟨wv, hwv, hfv⟩ := exists_opt_stake fw hmin_pos (hp1 v hv) (hp2 v hv)
  have hwu_le : wu ≤ w₁ := by
    by_contra hgt; push Not at hgt
    have := dphiW_strictAntiOn fw (hp1 u hu) (hp2 u hu)
      ⟨le_of_lt hw₁_pos, hw₁_lt⟩ ⟨le_of_lt hwu.1, hwu.2⟩ hgt
    linarith [hneg_all u hu]
  have hwv_le : wv ≤ w₁ := by
    by_contra hgt; push Not at hgt
    have := dphiW_strictAntiOn fw (hp1 v hv) (hp2 v hv)
      ⟨le_of_lt hw₁_pos, hw₁_lt⟩ ⟨le_of_lt hwv.1, hwv.2⟩ hgt
    linarith [hneg_all v hv]
  have hPhi_u : Phi fw (γ₁ u) (γ₂ u) = phi fw (γ₁ u) (γ₂ u) wu :=
    Phi_eq_of_dphiW_zero fw (hp1 u hu) (hp2 u hu) hwu hfu
  have hPhi_v : Phi fw (γ₁ v) (γ₂ v) = phi fw (γ₁ v) (γ₂ v) wv :=
    Phi_eq_of_dphiW_zero fw (hp1 v hv) (hp2 v hv) hwv hfv
  rw [hPhi_u, hPhi_v, Real.dist_eq, abs_lt]
  constructor
  · have hmax_v := isMaxOn_of_dphiW_zero fw (hp1 v hv) (hp2 v hv) hwv hfv wu ⟨le_of_lt hwu.1, hwu.2⟩
    have hnear := hmod (v, wu) ⟨hv, ⟨le_of_lt hwu.1, hwu_le⟩⟩ (u, wu) ⟨hu, ⟨le_of_lt hwu.1, hwu_le⟩⟩
      (by simpa [Prod.dist_eq] using hdist)
    rw [Real.dist_eq, abs_lt] at hnear
    dsimp only at hnear
    linarith
  · have hmax_u := isMaxOn_of_dphiW_zero fw (hp1 u hu) (hp2 u hu) hwu hfu wv ⟨le_of_lt hwv.1, hwv.2⟩
    have hnear := hmod (v, wv) ⟨hv, ⟨le_of_lt hwv.1, hwv_le⟩⟩ (u, wv) ⟨hu, ⟨le_of_lt hwv.1, hwv_le⟩⟩
      (by simpa [Prod.dist_eq] using hdist)
    rw [Real.dist_eq, abs_lt] at hnear
    dsimp only at hnear
    linarith

/-- Strict monotonicity of `Phi` in squared Sharpe ratio `s²` at fixed `μ > 0`. -/
theorem Phi_strictMono_sharpeSq {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    (hmin_pos : ∃ ω₀ : Ω, fw.W ω₀ = fw.minW ∧ 0 < fw.prob ω₀)
    {μ s₁ s₂ : ℝ} (hμ : 0 < μ) (hs₁ : 0 < s₁) (hlt : s₁ < s₂) :
    Phi fw μ s₁ < Phi fw μ s₂ := by
  apply lt_of_continuousOn_of_right_inc hlt
  · exact continuousOn_Phi_curve fw hmin_pos (le_of_lt hlt)
      continuousOn_const continuousOn_id (fun _ _ => hμ) (fun u hu => lt_of_lt_of_le hs₁ hu.1)
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hs₁ hu.1
    obtain ⟨wu, hwu, hfu⟩ := exists_opt_stake fw hmin_pos hμ hu_pos
    obtain ⟨d, hd_pos, hder⟩ := hasDerivAt_phi_s2_pos fw hμ hu_pos hwu
    -- From HasDerivAt with d > 0, there exists δ > 0 such that phi fw μ v wu > phi fw μ u wu for v ∈ (u, u+δ].
    have htend : Tendsto (fun v => (phi fw μ v wu - phi fw μ u wu) / (v - u)) (𝓝[>] u) (𝓝 d) := by
      have := hder.tendsto_slope_zero_right
      have hsub_t : Tendsto (fun v : ℝ => v - u) (𝓝[>] u) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h : Tendsto (fun v : ℝ => v - u) (𝓝 u) (𝓝 0) := by
            have := (continuous_id.tendsto u).sub (continuous_const.tendsto u : Tendsto (fun _ : ℝ => u) (𝓝 u) (𝓝 u))
            simpa only [id_eq, sub_self] using this
          exact h.mono_left (nhdsWithin_le_nhds (s := Ioi u) (a := u))
        · exact eventually_of_mem self_mem_nhdsWithin (fun v hv => by change 0 < v - u; linarith [mem_Ioi.mp hv])
      have hcomp := this.comp hsub_t
      refine hcomp.congr (fun v => ?_)
      simp [smul_eq_mul]; ring
    have hev : ∀ᶠ v in 𝓝[>] u, 0 < (phi fw μ v wu - phi fw μ u wu) / (v - u) :=
      htend.eventually (Ioi_mem_nhds hd_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_spec⟩ := hev
    refine ⟨δ / 2, by linarith, fun v hv => ?_⟩
    have hv_gt : u < v := hv.1
    have hv_dist : dist v u < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hv_gt)]
      have : v ≤ u + δ / 2 := le_trans hv.2 (min_le_left _ _)
      linarith
    have hq_pos : 0 < (phi fw μ v wu - phi fw μ u wu) / (v - u) := hδ_spec hv_dist hv_gt
    have hphi_lt : phi fw μ u wu < phi fw μ v wu := by
      have := (div_pos_iff_of_pos_right (sub_pos.mpr hv_gt)).mp hq_pos
      linarith
    have hv_pos : 0 < v := lt_trans hu_pos hv_gt
    obtain ⟨wv, hwv, hfv⟩ := exists_opt_stake fw hmin_pos hμ hv_pos
    calc Phi fw μ u = phi fw μ u wu := Phi_eq_of_dphiW_zero fw hμ hu_pos hwu hfu
      _ < phi fw μ v wu := hphi_lt
      _ ≤ phi fw μ v wv := isMaxOn_of_dphiW_zero fw hμ hv_pos hwv hfv wu ⟨le_of_lt hwu.1, hwu.2⟩
      _ = Phi fw μ v := (Phi_eq_of_dphiW_zero fw hμ hv_pos hwv hfv).symm

/-- Strict monotonicity of `Phi` in expected return `μ` at fixed `s² > 0`. -/
theorem Phi_strictMono_mu {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    (hmin_pos : ∃ ω₀ : Ω, fw.W ω₀ = fw.minW ∧ 0 < fw.prob ω₀)
    {μ₁ μ₂ s2 : ℝ} (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ₂) (hs : 0 < s2) :
    Phi fw μ₁ s2 < Phi fw μ₂ s2 := by
  apply lt_of_continuousOn_of_right_inc hlt
  · exact continuousOn_Phi_curve fw hmin_pos (le_of_lt hlt)
      continuousOn_id continuousOn_const (fun u hu => lt_of_lt_of_le hμ₁ hu.1) (fun _ _ => hs)
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hμ₁ hu.1
    obtain ⟨wu, hwu, hfu⟩ := exists_opt_stake fw hmin_pos hu_pos hs
    obtain ⟨d, hd_pos, hder⟩ := hasDerivAt_phi_mu_pos fw hu_pos hs hwu hfu
    have htend : Tendsto (fun v => (phi fw v s2 wu - phi fw u s2 wu) / (v - u)) (𝓝[>] u) (𝓝 d) := by
      have := hder.tendsto_slope_zero_right
      have hsub_t : Tendsto (fun v : ℝ => v - u) (𝓝[>] u) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h : Tendsto (fun v : ℝ => v - u) (𝓝 u) (𝓝 0) := by
            have := (continuous_id.tendsto u).sub (continuous_const.tendsto u : Tendsto (fun _ : ℝ => u) (𝓝 u) (𝓝 u))
            simpa only [id_eq, sub_self] using this
          exact h.mono_left (nhdsWithin_le_nhds (s := Ioi u) (a := u))
        · exact eventually_of_mem self_mem_nhdsWithin (fun v hv => by change 0 < v - u; linarith [mem_Ioi.mp hv])
      have hcomp := this.comp hsub_t
      refine hcomp.congr (fun v => ?_)
      simp [smul_eq_mul]; ring
    have hev : ∀ᶠ v in 𝓝[>] u, 0 < (phi fw v s2 wu - phi fw u s2 wu) / (v - u) :=
      htend.eventually (Ioi_mem_nhds hd_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_spec⟩ := hev
    refine ⟨δ / 2, by linarith, fun v hv => ?_⟩
    have hv_gt : u < v := hv.1
    have hv_dist : dist v u < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hv_gt)]
      have : v ≤ u + δ / 2 := le_trans hv.2 (min_le_left _ _)
      linarith
    have hq_pos : 0 < (phi fw v s2 wu - phi fw u s2 wu) / (v - u) := hδ_spec hv_dist hv_gt
    have hphi_lt : phi fw u s2 wu < phi fw v s2 wu := by
      have := (div_pos_iff_of_pos_right (sub_pos.mpr hv_gt)).mp hq_pos
      linarith
    have hv_pos : 0 < v := lt_trans hu_pos hv_gt
    obtain ⟨wv, hwv, hfv⟩ := exists_opt_stake fw hmin_pos hv_pos hs
    calc Phi fw u s2 = phi fw u s2 wu := Phi_eq_of_dphiW_zero fw hu_pos hs hwu hfu
      _ < phi fw v s2 wu := hphi_lt
      _ ≤ phi fw v s2 wv := isMaxOn_of_dphiW_zero fw hv_pos hs hwv hfv wu ⟨le_of_lt hwu.1, hwu.2⟩
      _ = Phi fw v s2 := (Phi_eq_of_dphiW_zero fw hv_pos hs hwv hfv).symm

/-! ## Section 8: Main theorems: Undominated-Lottery Conjecture (all steps!) -/

/-- Optimal log-growth of adding binary lottery `L` on top of independent wealth `fw`,
defined directly in `(p, b)` coordinates. -/
def growthWithLottery {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω) (L : BinaryLottery) : ℝ :=
  Phi fw L.mu L.sharpeSq

/-- **Main Theorem 1 (Dominance strictly increases optimal log-growth for ANY independent wealth):**
If `L₂` dominates `L₁` (`μ(L₁) ≤ μ(L₂)` and `Sharpe(L₁) ≤ Sharpe(L₂)`, with at least one strict),
then for ANY finitely supported strictly positive random wealth `fw` whose minimum outcome has
positive probability, `growthWithLottery fw L₁ < growthWithLottery fw L₂`. -/
theorem kelly_undominated_any_wealth {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (fw : FinWealth Ω)
    (hmin_pos : ∃ ω₀ : Ω, fw.W ω₀ = fw.minW ∧ 0 < fw.prob ω₀)
    (L₁ L₂ : BinaryLottery)
    (hmu : L₁.mu ≤ L₂.mu)
    (hsh : L₁.sharpe ≤ L₂.sharpe)
    (hstrict : L₁.mu < L₂.mu ∨ L₁.sharpe < L₂.sharpe) :
    growthWithLottery fw L₁ < growthWithLottery fw L₂ := by
  unfold growthWithLottery
  have hsh_sq : L₁.sharpeSq ≤ L₂.sharpeSq := (BinaryLottery.sharpe_le_iff_sharpeSq_le L₁ L₂).mp hsh
  rcases hstrict with hmu_lt | hsh_lt
  · rcases eq_or_lt_of_le hsh_sq with heq | hsq_lt
    · rw [← heq]
      exact Phi_strictMono_mu fw hmin_pos L₁.mu_pos hmu_lt L₁.sharpeSq_pos
    · exact lt_trans
        (Phi_strictMono_mu fw hmin_pos L₁.mu_pos hmu_lt L₁.sharpeSq_pos)
        (Phi_strictMono_sharpeSq fw hmin_pos L₂.mu_pos L₁.sharpeSq_pos hsq_lt)
  · have hsq_lt : L₁.sharpeSq < L₂.sharpeSq :=
      (BinaryLottery.sharpe_lt_iff_sharpeSq_lt L₁ L₂).mp hsh_lt
    rcases eq_or_lt_of_le hmu with heq | hmu_lt
    · rw [heq]
      exact Phi_strictMono_sharpeSq fw hmin_pos L₂.mu_pos L₁.sharpeSq_pos hsq_lt
    · exact lt_trans
        (Phi_strictMono_mu fw hmin_pos L₁.mu_pos hmu_lt L₁.sharpeSq_pos)
        (Phi_strictMono_sharpeSq fw hmin_pos L₂.mu_pos L₁.sharpeSq_pos hsq_lt)

/-- **Main Theorem 2 (Exact conjecture of Tepelyan & Lam, arXiv:2604.24723v2, fn. 4):**
If `L₂` strictly dominates `L₁` (`μ(L₁) < μ(L₂)` and `Sharpe(L₁) < Sharpe(L₂)`), then for ANY
existing portfolio wealth `fw` (such as `W* = 1 + ∑_{j ∈ S} w_j* r_j` at step `n`),
adding `L₂` yields strictly higher optimal expected log-wealth than adding `L₁`. -/
theorem kelly_undominated_lottery_conjecture {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (fw : FinWealth Ω)
    (hmin_pos : ∃ ω₀ : Ω, fw.W ω₀ = fw.minW ∧ 0 < fw.prob ω₀)
    (L₁ L₂ : BinaryLottery)
    (hmu : L₁.mu < L₂.mu)
    (hsh : L₁.sharpe < L₂.sharpe) :
    growthWithLottery fw L₁ < growthWithLottery fw L₂ :=
  kelly_undominated_any_wealth fw hmin_pos L₁ L₂ (le_of_lt hmu) (le_of_lt hsh) (Or.inl hmu)

/-- Sanity check: `growthWithLottery` agrees with the exact `(p, b)` formula on every `(μ, s²)`. -/
lemma growthWithLottery_eq_pb {Ω : Type*} [Fintype Ω] [Nonempty Ω] (fw : FinWealth Ω)
    (L : BinaryLottery) (w : ℝ) :
    phi fw L.mu L.sharpeSq w =
      ∑ ω, fw.prob ω * (L.p * Real.log (fw.W ω + w * L.b) +
                        (1 - L.p) * Real.log (fw.W ω - w)) := by
  unfold phi
  have hp := paramP_eq_of_lottery L
  have hb := paramB_eq_of_lottery L
  have hq : paramQ L.mu L.sharpeSq = 1 - L.p := by
    have := paramP_add_paramQ L.mu_pos L.sharpeSq_pos
    linarith
  simp_rw [hp, hb, hq]

#print axioms kelly_undominated_lottery_conjecture
#print axioms kelly_undominated_any_wealth

/-! ## Section 9: Full portfolio re-optimization theorem `G(S ∪ {L₁}) < G(S ∪ {L₂})` -/

/-- Product probability of outcome `ω : Fin k → Bool` for independent binary lotteries `S`. -/
def prodProb {k : ℕ} (S : Fin k → BinaryLottery) (ω : Fin k → Bool) : ℝ :=
  ∏ j : Fin k, if ω j then (S j).p else 1 - (S j).p

lemma prodProb_pos {k : ℕ} (S : Fin k → BinaryLottery) (ω : Fin k → Bool) :
    0 < prodProb S ω := by
  unfold prodProb
  refine Finset.prod_pos fun j _ => ?_
  split_ifs
  · exact (S j).p_pos
  · linarith [(S j).p_lt_one]

lemma prodProb_nonneg {k : ℕ} (S : Fin k → BinaryLottery) (ω : Fin k → Bool) :
    0 ≤ prodProb S ω :=
  le_of_lt (prodProb_pos S ω)

lemma prodProb_sum {k : ℕ} (S : Fin k → BinaryLottery) :
    ∑ ω : Fin k → Bool, prodProb S ω = 1 := by
  unfold prodProb
  have h := (Fintype.prod_sum (fun (j : Fin k) (b : Bool) =>
    if b then (S j).p else 1 - (S j).p)).symm
  rw [h]
  apply Finset.prod_eq_one
  intro j _
  simp

/-- Portfolio wealth at outcome `ω` when staking fraction `w j` on lottery `S j`. -/
def portWealth {k : ℕ} (S : Fin k → BinaryLottery) (w : Fin k → ℝ) (ω : Fin k → Bool) : ℝ :=
  1 + ∑ j : Fin k, w j * if ω j then (S j).b else -1

/-- Feasible no-borrowing, no-ruin portfolio weights: `w ≥ 0` and `∑ w < 1`. -/
def feasible {k : ℕ} (w : Fin k → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ ∑ j, w j < 1

lemma portWealth_all_false {k : ℕ} (S : Fin k → BinaryLottery) (w : Fin k → ℝ) :
    portWealth S w (fun _ => false) = 1 - ∑ j : Fin k, w j := by
  unfold portWealth
  simp [sub_eq_add_neg, Finset.sum_neg_distrib]

lemma portWealth_ge_all_false {k : ℕ} (S : Fin k → BinaryLottery) {w : Fin k → ℝ}
    (hw : ∀ j, 0 ≤ w j) (ω : Fin k → Bool) :
    portWealth S w (fun _ => false) ≤ portWealth S w ω := by
  unfold portWealth
  apply add_le_add_right
  refine Finset.sum_le_sum fun j _ => ?_
  apply mul_le_mul_of_nonneg_left _ (hw j)
  cases ω j <;> simp
  linarith [(S j).b_pos]

lemma portWealth_pos {k : ℕ} (S : Fin k → BinaryLottery) {w : Fin k → ℝ}
    (hw : feasible w) (ω : Fin k → Bool) :
    0 < portWealth S w ω := by
  have h1 := portWealth_ge_all_false S hw.1 ω
  rw [portWealth_all_false] at h1
  linarith [hw.2]

lemma portWealth_le_max {k : ℕ} (S : Fin k → BinaryLottery) {w : Fin k → ℝ}
    (hw : feasible w) (ω : Fin k → Bool) :
    portWealth S w ω ≤ 1 + ∑ j : Fin k, (S j).b := by
  unfold portWealth
  apply add_le_add_right
  refine Finset.sum_le_sum fun j _ => ?_
  have hwj_le : w j ≤ 1 := by
    have hle : w j ≤ ∑ i : Fin k, w i :=
      Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)
    linarith [hw.2]
  have hb := (S j).b_pos
  cases ω j <;> simp <;> nlinarith [hw.1 j]

/-- Package a feasible finite portfolio `(S, w)` as a `FinWealth (Fin k → Bool)`. -/
def toFinWealth {k : ℕ} (S : Fin k → BinaryLottery) (w : Fin k → ℝ) (hw : feasible w) :
    FinWealth (Fin k → Bool) where
  W := portWealth S w
  prob := prodProb S
  W_pos := portWealth_pos S hw
  prob_nonneg := prodProb_nonneg S
  prob_sum := prodProb_sum S

lemma toFinWealth_minW {k : ℕ} (S : Fin k → BinaryLottery) (w : Fin k → ℝ) (hw : feasible w) :
    (toFinWealth S w hw).minW = 1 - ∑ j : Fin k, w j := by
  apply le_antisymm
  · rw [← portWealth_all_false S w]
    exact (toFinWealth S w hw).minW_le (fun _ => false)
  · unfold FinWealth.minW
    rw [Finset.le_inf'_iff]
    intro ω _
    rw [← portWealth_all_false S w]
    exact portWealth_ge_all_false S hw.1 ω

lemma toFinWealth_min_pos {k : ℕ} (S : Fin k → BinaryLottery) (w : Fin k → ℝ) (hw : feasible w) :
    ∃ ω₀ : Fin k → Bool,
      (toFinWealth S w hw).W ω₀ = (toFinWealth S w hw).minW ∧
      0 < (toFinWealth S w hw).prob ω₀ := by
  refine ⟨fun _ => false, ?_, prodProb_pos S _⟩
  rw [toFinWealth_minW]
  exact portWealth_all_false S w

/-- Expected log-wealth of portfolio `(S, w)`. -/
def portGrowth {k : ℕ} (S : Fin k → BinaryLottery) (w : Fin k → ℝ) : ℝ :=
  ∑ ω : Fin k → Bool, prodProb S ω * Real.log (portWealth S w ω)

/-- Optimal expected log-growth over all feasible no-borrowing, no-ruin portfolios on `S`. -/
def G {k : ℕ} (S : Fin k → BinaryLottery) : ℝ :=
  sSup (portGrowth S '' {w : Fin k → ℝ | feasible w})

lemma feasible_zero {k : ℕ} : feasible (0 : Fin k → ℝ) := by
  refine ⟨fun _ => le_rfl, ?_⟩
  simp

lemma portGrowth_zero {k : ℕ} (S : Fin k → BinaryLottery) :
    portGrowth S 0 = 0 := by
  unfold portGrowth portWealth
  simp

lemma portGrowth_bddAbove {k : ℕ} (S : Fin k → BinaryLottery) :
    BddAbove (portGrowth S '' {w : Fin k → ℝ | feasible w}) := by
  let Wmax : ℝ := 1 + ∑ j : Fin k, (S j).b
  have hWmax_pos : 0 < Wmax := by
    have : 0 ≤ ∑ j : Fin k, (S j).b := Finset.sum_nonneg (fun j _ => le_of_lt (S j).b_pos)
    linarith
  refine ⟨Real.log Wmax, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  unfold portGrowth
  calc ∑ ω : Fin k → Bool, prodProb S ω * Real.log (portWealth S w ω)
      ≤ ∑ ω : Fin k → Bool, prodProb S ω * Real.log Wmax := by
        apply Finset.sum_le_sum; intro ω _
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (portWealth_pos S hw ω) (portWealth_le_max S hw ω))
          (prodProb_nonneg S ω)
    _ = (∑ ω : Fin k → Bool, prodProb S ω) * Real.log Wmax := by rw [← Finset.sum_mul]
    _ = Real.log Wmax := by rw [prodProb_sum, one_mul]

/-- The optimal expected log-growth `G S` is attained at some feasible portfolio `w*`
with `∀ j, 0 ≤ w* j` and `∑ j, w* j < 1`. -/
lemma exists_opt_portfolio {k : ℕ} (S : Fin k → BinaryLottery) :
    ∃ w : Fin k → ℝ, feasible w ∧ portGrowth S w = G S := by
  let ω₀ : Fin k → Bool := fun _ => false
  let p₀ : ℝ := prodProb S ω₀
  have hp₀_pos : 0 < p₀ := prodProb_pos S ω₀
  let Wmax : ℝ := 1 + ∑ j : Fin k, (S j).b
  have hWmax_ge_one : 1 ≤ Wmax := by
    have : 0 ≤ ∑ j : Fin k, (S j).b := Finset.sum_nonneg (fun j _ => le_of_lt (S j).b_pos)
    linarith
  have hlog_Wmax_nn : 0 ≤ Real.log Wmax := Real.log_nonneg hWmax_ge_one
  have hp₀_le_one : p₀ ≤ 1 := by
    have h := Finset.single_le_sum (fun ω _ => prodProb_nonneg S ω) (Finset.mem_univ ω₀)
    rwa [prodProb_sum] at h
  -- Choose η ∈ (0, 1/2] small enough that p₀ * log η + (1 - p₀) * log Wmax < 0.
  let η : ℝ := min (1 / 2) (Real.exp (-((1 - p₀) * Real.log Wmax) / p₀ - 1))
  have hη_pos : 0 < η := lt_min (by norm_num) (Real.exp_pos _)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_log : p₀ * Real.log η + (1 - p₀) * Real.log Wmax < 0 := by
    have hle : Real.log η ≤ -((1 - p₀) * Real.log Wmax) / p₀ - 1 := by
      calc Real.log η
          ≤ Real.log (Real.exp (-((1 - p₀) * Real.log Wmax) / p₀ - 1)) :=
            Real.log_le_log hη_pos (min_le_right _ _)
        _ = -((1 - p₀) * Real.log Wmax) / p₀ - 1 := Real.log_exp _
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hp₀_pos)
    have hsimp : p₀ * (-((1 - p₀) * Real.log Wmax) / p₀ - 1) =
        -((1 - p₀) * Real.log Wmax) - p₀ := by
      field_simp
    linarith
  -- Compact feasible subset K := {w | 0 ≤ w ∧ ∑ w ≤ 1 - η}.
  let K : Set (Fin k → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 - η}
  have hK_sub_feas : K ⊆ {w | feasible w} := by
    intro w hw; exact ⟨hw.1, by linarith [hw.2]⟩
  have h0_mem_K : (0 : Fin k → ℝ) ∈ K := by
    refine ⟨fun _ => le_rfl, ?_⟩
    simp; linarith
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.univ.pi (fun _ : Fin k => Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hsub : K ⊆ Set.univ.pi (fun _ : Fin k => Icc (0 : ℝ) 1) := by
      intro w hw j _
      refine ⟨hw.1 j, ?_⟩
      have := Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)
      linarith [hw.2]
    have hclosed : IsClosed K := by
      have h1 : IsClosed {w : Fin k → ℝ | ∀ j, 0 ≤ w j} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
      have hsum_cont : Continuous (fun w : Fin k → ℝ => ∑ j, w j) := by
        refine Finset.induction_on (Finset.univ : Finset (Fin k)) (by simpa using continuous_const) ?_
        intro a s ha ih
        simpa only [Finset.sum_insert ha] using (continuous_apply a).fun_add ih
      have h2 : IsClosed {w : Fin k → ℝ | ∑ j, w j ≤ 1 - η} :=
        isClosed_le hsum_cont continuous_const
      exact h1.inter h2
    exact hbox.of_isClosed_subset hclosed hsub
  have hcont : ContinuousOn (portGrowth S) K := by
    unfold portGrowth
    have hterm : ∀ ω : Fin k → Bool, ContinuousOn
        (fun w : Fin k → ℝ => prodProb S ω * Real.log (portWealth S w ω)) K := by
      intro ω
      refine continuousOn_const.mul ?_
      apply ContinuousOn.log
      · have hws : ContinuousOn (fun w : Fin k → ℝ => ∑ j : Fin k, w j * if ω j then (S j).b else -1) K := by
          refine Finset.induction_on (Finset.univ : Finset (Fin k)) (by simpa using continuousOn_const) ?_
          intro a s ha ih
          simpa only [Finset.sum_insert ha] using
            ((continuous_apply a).continuousOn.fun_mul continuousOn_const).fun_add ih
        exact continuousOn_const.add hws
      · intro w hw
        exact ne_of_gt (portWealth_pos S (hK_sub_feas hw) ω)
    refine Finset.induction_on (Finset.univ : Finset (Fin k → Bool)) (by simpa using continuousOn_const) ?_
    intro a s ha ih
    simpa only [Finset.sum_insert ha] using (hterm a).fun_add ih
  obtain ⟨w_opt, hw_K, hw_max⟩ := hK_compact.exists_isMaxOn ⟨0, h0_mem_K⟩ hcont
  have hw_feas : feasible w_opt := hK_sub_feas hw_K
  have hw_all : ∀ w, feasible w → portGrowth S w ≤ portGrowth S w_opt := by
    intro w hw
    by_cases hsum : ∑ j, w j ≤ 1 - η
    · exact hw_max ⟨hw.1, hsum⟩
    · push Not at hsum
      have hrest : ∑ ω ∈ Finset.univ.erase ω₀, prodProb S ω = 1 - p₀ := by
        have := Finset.add_sum_erase Finset.univ (prodProb S) (Finset.mem_univ ω₀)
        rw [prodProb_sum] at this
        linarith
      have hsplit : portGrowth S w =
          p₀ * Real.log (portWealth S w ω₀) +
          ∑ ω ∈ Finset.univ.erase ω₀, prodProb S ω * Real.log (portWealth S w ω) := by
        unfold portGrowth
        exact (Finset.add_sum_erase Finset.univ
          (fun ω => prodProb S ω * Real.log (portWealth S w ω)) (Finset.mem_univ ω₀)).symm
      have hterm0 : p₀ * Real.log (portWealth S w ω₀) ≤ p₀ * Real.log η := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hp₀_pos)
        apply Real.log_le_log (portWealth_pos S hw ω₀)
        rw [portWealth_all_false]
        linarith
      have hterms : ∑ ω ∈ Finset.univ.erase ω₀, prodProb S ω * Real.log (portWealth S w ω) ≤
          (1 - p₀) * Real.log Wmax := by
        calc ∑ ω ∈ Finset.univ.erase ω₀, prodProb S ω * Real.log (portWealth S w ω)
            ≤ ∑ ω ∈ Finset.univ.erase ω₀, prodProb S ω * Real.log Wmax := by
              apply Finset.sum_le_sum; intro ω _
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_log (portWealth_pos S hw ω) (portWealth_le_max S hw ω))
                (prodProb_nonneg S ω)
          _ = (∑ ω ∈ Finset.univ.erase ω₀, prodProb S ω) * Real.log Wmax := by
              rw [← Finset.sum_mul]
          _ = (1 - p₀) * Real.log Wmax := by rw [hrest]
      have hneg : portGrowth S w < 0 := by linarith
      have h0_le : 0 ≤ portGrowth S w_opt := by
        rw [← portGrowth_zero S]
        exact hw_max h0_mem_K
      linarith
  refine ⟨w_opt, hw_feas, le_antisymm ?_ ?_⟩
  · exact le_csSup (portGrowth_bddAbove S) ⟨w_opt, hw_feas, rfl⟩
  · exact csSup_le ⟨portGrowth S 0, 0, feasible_zero, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hw_all w hw)

lemma feasible_snoc_iff {k : ℕ} (w : Fin k → ℝ) (w₁ : ℝ) :
    feasible (Fin.snoc w w₁) ↔ feasible w ∧ 0 ≤ w₁ ∧ w₁ < 1 - ∑ j : Fin k, w j := by
  unfold feasible
  constructor
  · intro ⟨hnn, hsum⟩
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
    refine ⟨⟨fun j => by simpa [Fin.snoc_castSucc] using hnn j.castSucc, ?_⟩, ?_, by linarith⟩
    · have hw1 : 0 ≤ w₁ := by simpa [Fin.snoc_last] using hnn (Fin.last k)
      linarith
    · simpa [Fin.snoc_last] using hnn (Fin.last k)
  · rintro ⟨⟨hnn, _⟩, hw1, hlt⟩
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [Fin.snoc_last] using hw1
      · simpa [Fin.snoc_castSucc] using hnn i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      linarith

/-- Product decomposition: adding lottery `L` with stake `w₁` to portfolio `(S, w)`
has expected log-wealth `phi (toFinWealth S w hw) L.mu L.sharpeSq w₁`. -/
lemma portGrowth_snoc_eq_phi {k : ℕ} (S : Fin k → BinaryLottery) (L : BinaryLottery)
    (w : Fin k → ℝ) (hw : feasible w) (w₁ : ℝ) :
    portGrowth (Fin.snoc S L) (Fin.snoc w w₁) =
      phi (toFinWealth S w hw) L.mu L.sharpeSq w₁ := by
  rw [growthWithLottery_eq_pb]
  unfold portGrowth toFinWealth
  dsimp only
  let e : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun ω => (Fin.init ω, ω (Fin.last k))
      left_inv := fun ⟨ω, b⟩ => Prod.ext (by funext i; simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
      right_inv := fun ω => Fin.snoc_init_self ω }
  rw [← Fintype.sum_equiv e (fun p => prodProb (Fin.snoc S L) (Fin.snoc p.1 p.2) *
      Real.log (portWealth (Fin.snoc S L) (Fin.snoc w w₁) (Fin.snoc p.1 p.2)))
      (fun ω => prodProb (Fin.snoc S L) ω * Real.log (portWealth (Fin.snoc S L) (Fin.snoc w w₁) ω))
      (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  congr 1; ext ω
  rw [Fintype.sum_bool]
  have hp_true : prodProb (Fin.snoc S L) (Fin.snoc ω true) = prodProb S ω * L.p := by
    unfold prodProb
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  have hp_false : prodProb (Fin.snoc S L) (Fin.snoc ω false) = prodProb S ω * (1 - L.p) := by
    unfold prodProb
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  have hW_true : portWealth (Fin.snoc S L) (Fin.snoc w w₁) (Fin.snoc ω true) =
      portWealth S w ω + w₁ * L.b := by
    unfold portWealth
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, add_assoc]
  have hW_false : portWealth (Fin.snoc S L) (Fin.snoc w w₁) (Fin.snoc ω false) =
      portWealth S w ω - w₁ := by
    unfold portWealth
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, sub_eq_add_neg, add_assoc]
  rw [hp_true, hp_false, hW_true, hW_false]
  ring

/-- **Full Conjecture with Portfolio Re-optimization (Tepelyan & Lam, arXiv:2604.24723v2, fn. 4):**
For any finite set `S : Fin k → BinaryLottery` of independent binary lotteries and any two
binary lotteries `L₁, L₂` with `μ(L₁) ≤ μ(L₂)`, `Sharpe(L₁) ≤ Sharpe(L₂)`, and at least one
inequality strict, optimizing ALL weights jointly over `{w ≥ 0 : ∑ w < 1}` yields strictly
higher optimal expected log-wealth for `S ∪ {L₂}` than for `S ∪ {L₁}`:

  `G(Fin.snoc S L₁) < G(Fin.snoc S L₂)`. -/
theorem G_snoc_lt_of_dominated {k : ℕ} (S : Fin k → BinaryLottery)
    (L₁ L₂ : BinaryLottery)
    (hmu : L₁.mu ≤ L₂.mu)
    (hsh : L₁.sharpe ≤ L₂.sharpe)
    (hstrict : L₁.mu < L₂.mu ∨ L₁.sharpe < L₂.sharpe) :
    G (Fin.snoc S L₁) < G (Fin.snoc S L₂) := by
  obtain ⟨w_opt, hw_opt_feas, hw_opt_eq⟩ := exists_opt_portfolio (Fin.snoc S L₁)
  let w : Fin k → ℝ := Fin.init w_opt
  let w₁ : ℝ := w_opt (Fin.last k)
  have hsnoc_eq : Fin.snoc w w₁ = w_opt := Fin.snoc_init_self w_opt
  have hdecomp : feasible w ∧ 0 ≤ w₁ ∧ w₁ < 1 - ∑ j : Fin k, w j := by
    rw [← feasible_snoc_iff, hsnoc_eq]
    exact hw_opt_feas
  let fw := toFinWealth S w hdecomp.1
  have hmin_pos := toFinWealth_min_pos S w hdecomp.1
  have hminW_eq : fw.minW = 1 - ∑ j : Fin k, w j := toFinWealth_minW S w hdecomp.1
  have hw1_mem : w₁ ∈ Ico 0 fw.minW := ⟨hdecomp.2.1, by linarith [hdecomp.2.2, hminW_eq]⟩
  obtain ⟨w₁', hw₁'_Ioo, hfoc₁⟩ := exists_opt_stake fw hmin_pos L₁.mu_pos L₁.sharpeSq_pos
  obtain ⟨w₂', hw₂'_Ioo, hfoc₂⟩ := exists_opt_stake fw hmin_pos L₂.mu_pos L₂.sharpeSq_pos
  have hfeas₂ : feasible (Fin.snoc w w₂') := by
    rw [feasible_snoc_iff]
    exact ⟨hdecomp.1, le_of_lt hw₂'_Ioo.1, by linarith [hw₂'_Ioo.2, hminW_eq]⟩
  calc G (Fin.snoc S L₁)
      = portGrowth (Fin.snoc S L₁) w_opt := hw_opt_eq.symm
    _ = portGrowth (Fin.snoc S L₁) (Fin.snoc w w₁) := by rw [hsnoc_eq]
    _ = phi fw L₁.mu L₁.sharpeSq w₁ := portGrowth_snoc_eq_phi S L₁ w hdecomp.1 w₁
    _ ≤ phi fw L₁.mu L₁.sharpeSq w₁' :=
        isMaxOn_of_dphiW_zero fw L₁.mu_pos L₁.sharpeSq_pos hw₁'_Ioo hfoc₁ w₁ hw1_mem
    _ = growthWithLottery fw L₁ := by
        unfold growthWithLottery
        exact (Phi_eq_of_dphiW_zero fw L₁.mu_pos L₁.sharpeSq_pos hw₁'_Ioo hfoc₁).symm
    _ < growthWithLottery fw L₂ :=
        kelly_undominated_any_wealth fw hmin_pos L₁ L₂ hmu hsh hstrict
    _ = phi fw L₂.mu L₂.sharpeSq w₂' := by
        unfold growthWithLottery
        exact Phi_eq_of_dphiW_zero fw L₂.mu_pos L₂.sharpeSq_pos hw₂'_Ioo hfoc₂
    _ = portGrowth (Fin.snoc S L₂) (Fin.snoc w w₂') :=
        (portGrowth_snoc_eq_phi S L₂ w hdecomp.1 w₂').symm
    _ ≤ G (Fin.snoc S L₂) :=
        le_csSup (portGrowth_bddAbove (Fin.snoc S L₂)) ⟨Fin.snoc w w₂', hfeas₂, rfl⟩

/-- Exact strict-dominance corollary (`μ(L₁) < μ(L₂)` and `Sharpe(L₁) < Sharpe(L₂)`). -/
theorem G_snoc_lt_of_strict_dominated {k : ℕ} (S : Fin k → BinaryLottery)
    (L₁ L₂ : BinaryLottery)
    (hmu : L₁.mu < L₂.mu)
    (hsh : L₁.sharpe < L₂.sharpe) :
    G (Fin.snoc S L₁) < G (Fin.snoc S L₂) :=
  G_snoc_lt_of_dominated S L₁ L₂ (le_of_lt hmu) (le_of_lt hsh) (Or.inl hmu)

#print axioms G_snoc_lt_of_dominated
#print axioms G_snoc_lt_of_strict_dominated

end KellyUndominated
