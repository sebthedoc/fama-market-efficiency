import Mathlib

/-!
# General theorem: `q_sat` is beaten in every saturated oversight game

Formalizes the general refutation of the open question in Section 6.5
(Proposition 4.15 and Definition 4.1) of Lovén and Tarkoma,
*"The Endogeneity of Miscalibration: Impossibility and Escape in Scored Reporting"*,
arXiv:2605.07671v4 (19 November 2026):

> "whether `q_sat` beats every rule approving types below `p_min` (Proposition 4.15)"

For **every** oversight game `g` satisfying Definition 4.1, hypothesis `(A1)`,
and the saturated regime `D_G(p_min, 1) < γ / β`: with **both** endpoint
divergences `D_G(p, 0)` and `D_G(p, 1)` defined explicitly as one-sided limits
in `EReal` from `(0, 1)` (never calling the two-sided `deriv G 1` or `deriv G 0`),
we prove:
1. `G` admits a finite left derivative limit `G₁ = lim_{r ↑ 1} G'(r)` (derived from
   `D_G(p_min, 1) < ∞`, not assumed).
2. `D_G(p, 1) = G(p) - G(1) - G₁ (p - 1)` for all `p ∈ [0, 1]`, and `D_G(0, 0) = 0`.
3. Raising the intensity of `q_sat` slightly to `λ = λ_sat + δ ∈ (λ_sat, 1)` yields
   an admissible step rule `q_λ(r) = λ · 1{r ≥ 1}` that approves a non-empty open
   interval `(p₀, p_min)` of types below `p_min` and satisfies
   `W(q_sat) < W(q_λ)`.

The full unconstrained optimum in the saturated regime remains open.
`Main.lean` is left untouched.
-/

noncomputable section

namespace LovenTarkomaQSatGeneral

open Set MeasureTheory Filter Topology

/-- Interior Bregman divergence `D_G(p, r) = G(p) - G(r) - G'(r)(p - r)` for `r ∈ (0, 1)`. -/
def bregmanInt (G : ℝ → ℝ) (p r : ℝ) : ℝ :=
  G p - G r - deriv G r * (p - r)

/-- Exact endpoint-extended Bregman divergence `D : [0, 1]^2 → EReal` matching
the print: equals `bregmanInt` on `(0, 1)`, and equals the one-sided limit
from `(0, 1)` at both endpoints `r = 0` and `r = 1`. -/
def isBregmanExt (G : ℝ → ℝ) (D : ℝ → ℝ → EReal) : Prop :=
  (∀ p ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, D p r = (bregmanInt G p r : EReal)) ∧
  (∀ p ∈ Icc (0 : ℝ) 1,
    Tendsto (fun r => (bregmanInt G p r : EReal)) (nhdsWithin 0 (Ioi 0)) (nhds (D p 0))) ∧
  (∀ p ∈ Icc (0 : ℝ) 1,
    Tendsto (fun r => (bregmanInt G p r : EReal)) (nhdsWithin 1 (Iio 1)) (nhds (D p 1)))

/-- Generator regularity hypothesis `(A1)`: continuous and strictly convex on
`[0, 1]`, continuously differentiable on `(0, 1)`. -/
def satisfiesA1 (G : ℝ → ℝ) : Prop :=
  ContinuousOn G (Icc 0 1) ∧
  StrictConvexOn ℝ (Icc 0 1) G ∧
  DifferentiableOn ℝ G (Ioo 0 1) ∧
  ContinuousOn (deriv G) (Ioo 0 1)

/-- An oversight game `(Θ_O, R_O, Ω_O, G, F, u_s, u_f, u_d, β, γ)` from
Definition 4.1 (without fixing the approval rule `q`). -/
structure OversightGame where
  G : ℝ → ℝ
  f : ℝ → ℝ
  u_s : ℝ
  u_d : ℝ
  u_f : ℝ
  β : ℝ
  γ : ℝ
  hu_sd : u_d < u_s
  hu_fd : u_f < u_d
  hβ : 0 < β
  hγ : 0 < γ
  hf_cont : ContinuousOn f (Icc 0 1)
  hf_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < f p
  hf_int : ∫ p in (0 : ℝ)..1, f p = 1

/-- First-best threshold `p_min = (u_d - u_f) / (u_s - u_f)`. -/
def OversightGame.pMin (g : OversightGame) : ℝ :=
  (g.u_d - g.u_f) / (g.u_s - g.u_f)

/-- Stake `A = u_s - u_f`. -/
def OversightGame.stake (g : OversightGame) : ℝ :=
  g.u_s - g.u_f

/-- Net gain `Π(p) = A (p - p_min)` from approving type `p`. -/
def OversightGame.Pi (g : OversightGame) (p : ℝ) : ℝ :=
  g.stake * (p - g.pMin)

lemma OversightGame.stake_pos (g : OversightGame) : 0 < g.stake := by
  unfold OversightGame.stake; linarith [g.hu_fd, g.hu_sd]

lemma OversightGame.pMin_pos (g : OversightGame) : 0 < g.pMin := by
  unfold OversightGame.pMin
  exact div_pos (sub_pos.mpr g.hu_fd) (sub_pos.mpr (lt_trans g.hu_fd g.hu_sd))

lemma OversightGame.pMin_lt_one (g : OversightGame) : g.pMin < 1 := by
  unfold OversightGame.pMin
  rw [div_lt_one (sub_pos.mpr (lt_trans g.hu_fd g.hu_sd))]
  linarith [g.hu_sd]

lemma OversightGame.pMin_mem_Ioo (g : OversightGame) : g.pMin ∈ Ioo (0 : ℝ) 1 :=
  ⟨g.pMin_pos, g.pMin_lt_one⟩

/-- Agent's combined objective `V(r; p) = -β D(p, r) + γ q(r)` in `EReal`. -/
def agentObj (g : OversightGame) (D : ℝ → ℝ → EReal) (q : ℝ → ℝ) (p r : ℝ) : EReal :=
  if D p r = ⊤ then ⊥ else ((-g.β * (D p r).toReal + g.γ * q r : ℝ) : EReal)

/-- Global best-response set `arg max_{r ∈ [0, 1]} V(r; p)`. -/
def argmaxSet (g : OversightGame) (D : ℝ → ℝ → EReal) (q : ℝ → ℝ) (p : ℝ) : Set ℝ :=
  {r ∈ Icc (0 : ℝ) 1 | ∀ r' ∈ Icc (0 : ℝ) 1, agentObj g D q p r' ≤ agentObj g D q p r}

/-- Admissible approval rule under Definition 4.1: maps `[0, 1]` to `[0, 1]`
and has a non-empty `argmax` at every type `p ∈ [0, 1]`. -/
def admissible (g : OversightGame) (D : ℝ → ℝ → EReal) (q : ℝ → ℝ) : Prop :=
  (∀ r ∈ Icc (0 : ℝ) 1, q r ∈ Icc (0 : ℝ) 1) ∧
  ∀ p ∈ Icc (0 : ℝ) 1, (argmaxSet g D q p).Nonempty

/-- Principal-favorable induced screening probability
`τ(p) = max { q(r) : r ∈ arg max_{r ∈ [0, 1]} V(r; p) }`. -/
def tau (g : OversightGame) (D : ℝ → ℝ → EReal) (q : ℝ → ℝ) (p : ℝ) : ℝ :=
  sSup (q '' argmaxSet g D q p)

/-- Principal's expected utility `W(q) = u_d + ∫_0^1 τ(p) Π(p) f(p) dp`. -/
def welfare (g : OversightGame) (D : ℝ → ℝ → EReal) (q : ℝ → ℝ) : ℝ :=
  g.u_d + ∫ p in (0 : ℝ)..1, tau g D q p * g.Pi p * g.f p

/-- Saturation intensity `λ_sat = β D_G(p_min, 1) / γ`. -/
def lambdaSat (g : OversightGame) (D : ℝ → ℝ → EReal) : ℝ :=
  g.β * (D g.pMin 1).toReal / g.γ

/-- Parametric step rule `q_λ(r) = λ · 1{r ≥ 1}`. -/
def qStep (lam : ℝ) (r : ℝ) : ℝ :=
  if 1 ≤ r then lam else 0

/-- The reduced-intensity exact-screening rule `q_sat(r) = λ_sat · 1{r ≥ 1}`. -/
def qSat (g : OversightGame) (D : ℝ → ℝ → EReal) (r : ℝ) : ℝ :=
  qStep (lambdaSat g D) r

/-! ### Convexity and endpoint analysis under `(A1)` -/

section Convexity

variable {G : ℝ → ℝ}

/-- Supporting-hyperplane inequality for `G` satisfying `(A1)` at any interior point `r ∈ (0, 1)`. -/
lemma bregmanInt_nonneg (hA1 : satisfiesA1 G) {p r : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 ≤ bregmanInt G p r := by
  have hconv : ConvexOn ℝ (Icc 0 1) G := hA1.2.1.convexOn
  have hd : HasDerivAt G (deriv G r) r :=
    ((hA1.2.2.1 r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  have hline : HasDerivAt (fun t : ℝ => G (r + t * (p - r))) (deriv G r * (p - r)) 0 := by
    have haff : HasDerivAt (fun t : ℝ => r + t * (p - r)) (p - r) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (p - r)).const_add r
      simpa using this
    have hd0 : HasDerivAt G (deriv G r) (r + (0 : ℝ) * (p - r)) := by simpa using hd
    change HasDerivAt (G ∘ fun t : ℝ => r + t * (p - r)) (deriv G r * (p - r)) 0
    simpa using hd0.comp (0 : ℝ) haff
  have hslope_lim : Tendsto (fun t : ℝ => (G (r + t * (p - r)) - G r) / t)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (deriv G r * (p - r))) := by
    have := hline.tendsto_slope_zero_right
    simpa [slope_def_field, smul_eq_mul, add_comm, mul_comm, div_eq_inv_mul] using this
  have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      (G (r + t * (p - r)) - G r) / t ≤ G p - G r := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hcv := hconv.2 (Ioo_subset_Icc_self hr) hp
      (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
    have hpt : (1 - t) • r + t • p = r + t * (p - r) := by simp [smul_eq_mul]; ring
    rw [hpt] at hcv
    simp only [smul_eq_mul] at hcv
    rw [div_le_iff₀ ht.1]
    linarith
  have hres : deriv G r * (p - r) ≤ G p - G r := le_of_tendsto hslope_lim hle
  unfold bregmanInt
  linarith

/-- Strict supporting-hyperplane inequality for distinct `p ≠ r` with `r ∈ (0, 1)`. -/
lemma bregmanInt_pos (hA1 : satisfiesA1 G) {p r : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (hpr : p ≠ r) :
    0 < bregmanInt G p r := by
  have hsc := hA1.2.1
  have hm_mem : (p + r) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hp.1, hr.1], by linarith [hp.2, hr.2]⟩
  have hstrict : G ((p + r) / 2) < (1 / 2 : ℝ) * G p + (1 / 2 : ℝ) * G r := by
    have := hsc.2 hp (Ioo_subset_Icc_self hr) hpr
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • r = (p + r) / 2 := by
      simp [smul_eq_mul]; ring
    rw [hpt] at this
    simpa [smul_eq_mul] using this
  have hnonneg : 0 ≤ bregmanInt G ((p + r) / 2) r :=
    bregmanInt_nonneg hA1 hm_mem hr
  unfold bregmanInt at hnonneg ⊢
  linarith

/-- Under `(A1)`, `deriv G` is strictly increasing on `(0, 1)`. -/
lemma deriv_strictMonoOn (hA1 : satisfiesA1 G) :
    StrictMonoOn (deriv G) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have h1 : 0 < bregmanInt G y x := bregmanInt_pos hA1 (Ioo_subset_Icc_self hy) hx (ne_of_gt hxy)
  have h2 : 0 < bregmanInt G x y := bregmanInt_pos hA1 (Ioo_subset_Icc_self hx) hy (ne_of_lt hxy)
  unfold bregmanInt at h1 h2
  have hpos : 0 < y - x := sub_pos.mpr hxy
  nlinarith

/-- Every endpoint extension `D` of `G` under `(A1)` is nonnegative on `[0, 1]^2`. -/
lemma bregmanExt_nonneg (hA1 : satisfiesA1 G) {D : ℝ → ℝ → EReal}
    (hD : isBregmanExt G D) {p r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    (0 : EReal) ≤ D p r := by
  by_cases h0 : r = 0
  · subst h0
    have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), (0 : EReal) ≤ (bregmanInt G p x : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
      exact_mod_cast bregmanInt_nonneg hA1 hp hx
    exact ge_of_tendsto (hD.2.1 p hp) hev
  · by_cases h1 : r = 1
    · subst h1
      have hev : ∀ᶠ x in nhdsWithin (1 : ℝ) (Iio 1), (0 : EReal) ≤ (bregmanInt G p x : EReal) := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
        exact_mod_cast bregmanInt_nonneg hA1 hp hx
      exact ge_of_tendsto (hD.2.2 p hp) hev
    · have hr_oo : r ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hr.1 (Ne.symm h0), lt_of_le_of_ne hr.2 h1⟩
      rw [hD.1 p hp r hr_oo]
      exact_mod_cast bregmanInt_nonneg hA1 hp hr_oo

/-- Under `(A1)`, `D(0, 0) = 0` (by squeezing `0 ≤ G(0) - G(r) + r G'(r) ≤ G(0) - G(r) + r G'(1/2)`). -/
lemma bregmanExt_zero_zero (hA1 : satisfiesA1 G) {D : ℝ → ℝ → EReal}
    (hD : isBregmanExt G D) : D 0 0 = 0 := by
  have hmono := deriv_strictMonoOn hA1
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hlim_real : Tendsto (fun r => bregmanInt G 0 r) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ))
      (h := fun r => G 0 - G r + r * deriv G (1 / 2)) tendsto_const_nhds ?_ ?_ ?_
    · have hG0 : Tendsto G (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (G 0)) := by
        have hcont : ContinuousWithinAt G (Icc 0 1) 0 := hA1.1 0 (by norm_num)
        rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
        exact hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      have hsub : Tendsto (fun r : ℝ => G 0 - G r) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using (tendsto_const_nhds (x := G 0)).sub hG0
      have hmul : Tendsto (fun r : ℝ => r * deriv G (1 / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have ht : Tendsto (fun r : ℝ => r * deriv G (1 / 2)) (nhds 0) (nhds (0 * deriv G (1 / 2))) :=
          (continuous_id.mul continuous_const).tendsto 0
        simpa using ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using hsub.add hmul
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      exact bregmanInt_nonneg hA1 (by norm_num) ⟨hr.1, by linarith [hr.2]⟩
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      unfold bregmanInt
      have hd : deriv G r ≤ deriv G (1 / 2) :=
        le_of_lt (hmono ⟨hr.1, by linarith [hr.2]⟩ hhalf hr.2)
      nlinarith [hr.1]
  have hlim_ereal : Tendsto (fun r => (bregmanInt G 0 r : EReal))
      (nhdsWithin 0 (Ioi 0)) (nhds (0 : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hlim_real
  exact tendsto_nhds_unique (hD.2.1 0 (by norm_num)) hlim_ereal

/-- Under `(A1)`, if `D(p₀, 1) < ⊤` for some `p₀ ∈ (0, 1)`, then `deriv G` has a
finite left limit `G₁` at `1`, and `D(p, 1) = G(p) - G(1) - G₁(p - 1)` for all `p ∈ [0, 1]`. -/
lemma exists_left_deriv_limit_of_finite (hA1 : satisfiesA1 G) {D : ℝ → ℝ → EReal}
    (hD : isBregmanExt G D) {p0 : ℝ} (hp0 : p0 ∈ Ioo (0 : ℝ) 1) (hfin : D p0 1 ≠ ⊤) :
    ∃ G1 : ℝ,
      Tendsto (deriv G) (nhdsWithin 1 (Iio 1)) (nhds G1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1, deriv G p < G1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1, D p 1 = ((G p - G 1 - G1 * (p - 1) : ℝ) : EReal)) := by
  have hp0_cc : p0 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp0
  have hD0_nonneg : (0 : EReal) ≤ D p0 1 := bregmanExt_nonneg hA1 hD hp0_cc (by norm_num)
  have hD0_ne_bot : D p0 1 ≠ ⊥ := by
    intro hb; rw [hb] at hD0_nonneg; exact not_le_of_gt (EReal.bot_lt_coe 0) hD0_nonneg
  set d0 : ℝ := (D p0 1).toReal
  have hD0_eq : D p0 1 = (d0 : EReal) := (EReal.coe_toReal hfin hD0_ne_bot).symm
  have hlim_d0 : Tendsto (fun r => bregmanInt G p0 r) (nhdsWithin 1 (Iio 1)) (nhds d0) := by
    have ht := hD.2.2 p0 hp0_cc
    rw [hD0_eq] at ht
    exact EReal.tendsto_coe.mp ht
  have hG1_cont : Tendsto G (nhdsWithin 1 (Iio 1)) (nhds (G 1)) := by
    have hcont : ContinuousWithinAt G (Icc 0 1) 1 := hA1.1 1 (by norm_num)
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0 : ℝ) < 1)]
    exact hcont.tendsto.mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
  have hden : Tendsto (fun r : ℝ => r - p0) (nhdsWithin 1 (Iio 1)) (nhds (1 - p0)) :=
    ((continuous_id.sub continuous_const : Continuous fun r : ℝ => r - p0).tendsto 1).mono_left
      nhdsWithin_le_nhds
  set G1 : ℝ := (d0 - G p0 + G 1) / (1 - p0)
  have hlim_G1 : Tendsto (deriv G) (nhdsWithin 1 (Iio 1)) (nhds G1) := by
    have hquot : Tendsto (fun r => (bregmanInt G p0 r - G p0 + G r) / (r - p0))
        (nhdsWithin 1 (Iio 1)) (nhds G1) :=
      ((hlim_d0.sub tendsto_const_nhds).add hG1_cont).div hden (ne_of_gt (sub_pos.mpr hp0.2))
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hp0.2] with r hr
    unfold bregmanInt
    have hne : r - p0 ≠ 0 := ne_of_gt (sub_pos.mpr hr.1)
    field_simp [hne]
    ring
  have hlt_G1 : ∀ p ∈ Ioo (0 : ℝ) 1, deriv G p < G1 := by
    intro p hp
    have hmono := deriv_strictMonoOn hA1
    have hmid : (p + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hstep1 : deriv G p < deriv G ((p + 1) / 2) := hmono hp hmid (by linarith [hp.2])
    have hev : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), deriv G ((p + 1) / 2) ≤ deriv G r := by
      filter_upwards [Ioo_mem_nhdsLT hmid.2] with r hr
      exact le_of_lt (hmono hmid ⟨by linarith [hmid.1, hr.1], hr.2⟩ hr.1)
    have hstep2 : deriv G ((p + 1) / 2) ≤ G1 := ge_of_tendsto hlim_G1 hev
    linarith
  have hDp1 : ∀ p ∈ Icc (0 : ℝ) 1, D p 1 = ((G p - G 1 - G1 * (p - 1) : ℝ) : EReal) := by
    intro p hp
    have hlim_real : Tendsto (fun r => bregmanInt G p r) (nhdsWithin 1 (Iio 1))
        (nhds (G p - G 1 - G1 * (p - 1))) := by
      unfold bregmanInt
      have hid : Tendsto (fun r : ℝ => p - r) (nhdsWithin 1 (Iio 1)) (nhds (p - 1)) :=
        (continuous_const.sub continuous_id : Continuous fun r : ℝ => p - r).tendsto 1
          |>.mono_left nhdsWithin_le_nhds
      exact (tendsto_const_nhds.sub hG1_cont).sub (hlim_G1.mul hid)
    have hlim_ereal : Tendsto (fun r => (bregmanInt G p r : EReal)) (nhdsWithin 1 (Iio 1))
        (nhds ((G p - G 1 - G1 * (p - 1) : ℝ) : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hlim_real
    exact tendsto_nhds_unique (hD.2.2 p hp) hlim_ereal
  exact ⟨G1, hlim_G1, hlt_G1, hDp1⟩

end Convexity

/-! ### Step-rule analysis and the general theorem -/

private lemma bregmanExt_self {G : ℝ → ℝ} {D : ℝ → ℝ → EReal}
    (hA1 : satisfiesA1 G) (hD : isBregmanExt G D) {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    D p p = 0 := by
  by_cases h0 : p = 0
  · subst h0; exact bregmanExt_zero_zero hA1 hD
  · have hp_oo : p ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hp.1 (Ne.symm h0), hp.2⟩
    rw [hD.1 p (Ioo_subset_Icc_self hp_oo) p hp_oo]
    unfold bregmanInt; simp

private lemma agentObj_step_le_zero (g : OversightGame) {D : ℝ → ℝ → EReal}
    (hA1 : satisfiesA1 g.G) (hD : isBregmanExt g.G D)
    (lam : ℝ) {p r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1) :
    agentObj g D (qStep lam) p r ≤ 0 := by
  unfold agentObj qStep
  rw [if_neg (not_le.mpr hr.2)]
  split_ifs with htop
  · exact bot_le
  · have hnn : (0 : EReal) ≤ D p r := bregmanExt_nonneg hA1 hD hp (Ico_subset_Icc_self hr)
    have htr : 0 ≤ (D p r).toReal := EReal.toReal_nonneg hnn
    have : -g.β * (D p r).toReal + g.γ * 0 ≤ 0 := by nlinarith [g.hβ]
    exact_mod_cast this

private lemma agentObj_step_self (g : OversightGame) {D : ℝ → ℝ → EReal}
    (hA1 : satisfiesA1 g.G) (hD : isBregmanExt g.G D)
    (lam : ℝ) {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    agentObj g D (qStep lam) p p = 0 := by
  unfold agentObj qStep
  rw [if_neg (not_le.mpr hp.2), bregmanExt_self hA1 hD hp]
  simp

private lemma agentObj_step_one (g : OversightGame) {D : ℝ → ℝ → EReal}
    (C : ℝ → ℝ) (hC : ∀ p ∈ Icc (0 : ℝ) 1, D p 1 = (C p : EReal))
    (lam : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    agentObj g D (qStep lam) p 1 = ((g.γ * lam - g.β * C p : ℝ) : EReal) := by
  unfold agentObj qStep
  rw [if_pos (le_refl 1), hC p hp, if_neg (EReal.coe_ne_top _), EReal.toReal_coe]
  congr 1; ring

private lemma tau_step (g : OversightGame) {D : ℝ → ℝ → EReal}
    (hA1 : satisfiesA1 g.G) (hD : isBregmanExt g.G D)
    (C : ℝ → ℝ) (hC : ∀ p ∈ Icc (0 : ℝ) 1, D p 1 = (C p : EReal)) (hC1 : C 1 = 0)
    {lam : ℝ} (hlam0 : 0 < lam) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    tau g D (qStep lam) p = if g.β * C p ≤ g.γ * lam then lam else 0 := by
  unfold tau
  by_cases h : g.β * C p ≤ g.γ * lam
  · rw [if_pos h]
    have hmem : lam ∈ qStep lam '' argmaxSet g D (qStep lam) p := by
      refine ⟨1, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
      · intro r' hr'
        by_cases h1 : r' = 1
        · rw [h1]
        · have hle := agentObj_step_le_zero g hA1 hD lam hp ⟨hr'.1, lt_of_le_of_ne hr'.2 h1⟩
          rw [agentObj_step_one g C hC lam hp]
          exact le_trans hle (by exact_mod_cast (sub_nonneg.mpr h))
      · simp [qStep]
    have hub : ∀ y ∈ qStep lam '' argmaxSet g D (qStep lam) p, y ≤ lam := by
      rintro y ⟨r, _, rfl⟩
      unfold qStep; split_ifs <;> linarith
    exact le_antisymm (csSup_le ⟨lam, hmem⟩ hub) (le_csSup ⟨lam, hub⟩ hmem)
  · rw [if_neg h]
    push_neg at h
    have hp_lt : p < 1 := by
      by_contra hc; push_neg at hc
      have hp1 : p = 1 := le_antisymm hp.2 hc
      rw [hp1, hC1, mul_zero] at h
      linarith [mul_pos g.hγ hlam0]
    have hmem : (0 : ℝ) ∈ qStep lam '' argmaxSet g D (qStep lam) p := by
      refine ⟨p, ⟨hp, ?_⟩, ?_⟩
      · intro r' hr'
        rw [agentObj_step_self g hA1 hD lam ⟨hp.1, hp_lt⟩]
        by_cases h1 : r' = 1
        · rw [h1, agentObj_step_one g C hC lam hp]
          exact_mod_cast (le_of_lt (sub_neg.mpr h))
        · exact agentObj_step_le_zero g hA1 hD lam hp ⟨hr'.1, lt_of_le_of_ne hr'.2 h1⟩
      · simp [qStep, not_le.mpr hp_lt]
    have hub : ∀ y ∈ qStep lam '' argmaxSet g D (qStep lam) p, y ≤ 0 := by
      rintro y ⟨r, ⟨hr_mem, hr_max⟩, rfl⟩
      by_cases h1 : r = 1
      · exfalso
        have := hr_max p hp
        rw [h1, agentObj_step_one g C hC lam hp,
            agentObj_step_self g hA1 hD lam ⟨hp.1, hp_lt⟩] at this
        have hpos : (0 : ℝ) ≤ g.γ * lam - g.β * C p := by exact_mod_cast this
        linarith
      · simp [qStep, not_le.mpr (lt_of_le_of_ne hr_mem.2 h1)]
    exact le_antisymm (csSup_le ⟨0, hmem⟩ hub) (le_csSup ⟨0, hub⟩ hmem)

/-- **Main general theorem.** In **every** saturated oversight game meeting
Definition 4.1 and hypothesis `(A1)`, with both endpoint divergences `D(p, 0)`
and `D(p, 1)` defined as one-sided limits from `(0, 1)`, there is an admissible
approval rule `q` mapping `[0, 1]` to `[0, 1]` that approves a non-empty open
interval `(p₀, p_min)` of types below `p_min` and strictly beats `q_sat`:
`W(q_sat) < W(q)`. -/
theorem qsat_never_optimal (g : OversightGame) (D : ℝ → ℝ → EReal)
    (hA1 : satisfiesA1 g.G) (hD : isBregmanExt g.G D)
    (hsat : D g.pMin 1 < ((g.γ / g.β : ℝ) : EReal)) :
    ∃ (q : ℝ → ℝ) (p0 : ℝ),
      admissible g D q ∧
      0 ≤ p0 ∧ p0 < g.pMin ∧
      (∀ p ∈ Ioo p0 g.pMin, 0 < tau g D q p) ∧
      welfare g D (qSat g D) < welfare g D q := by
  have hpMin_oo : g.pMin ∈ Ioo (0 : ℝ) 1 := g.pMin_mem_Ioo
  have hpMin_cc : g.pMin ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hpMin_oo
  -- Step 1: finite left derivative limit G₁ at 1 and explicit C(p) = D(p, 1).
  have hfin : D g.pMin 1 ≠ ⊤ := ne_top_of_lt hsat
  obtain ⟨G1, _, hlt_G1, hDp1⟩ := exists_left_deriv_limit_of_finite hA1 hD hpMin_oo hfin
  set C : ℝ → ℝ := fun p => g.G p - g.G 1 - G1 * (p - 1) with hC_def
  have hC1 : C 1 = 0 := by simp [hC_def]
  have hC_cont : ContinuousOn C (Icc 0 1) :=
    (hA1.1.sub continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hC_deriv : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt C (deriv g.G p - G1) p := by
    intro p hp
    have hdG : HasDerivAt g.G (deriv g.G p) p :=
      ((hA1.2.2.1 p hp).differentiableAt (isOpen_Ioo.mem_nhds hp)).hasDerivAt
    have hdlin : HasDerivAt (fun x : ℝ => G1 * (x - 1)) G1 p := by
      simpa using ((hasDerivAt_id p).sub_const 1).const_mul G1
    exact (hdG.sub_const (g.G 1)).sub hdlin
  have hC_strictAnti : StrictAntiOn C (Icc (0 : ℝ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1) hC_cont (by
      intro p hp
      rw [interior_Icc] at hp
      rw [(hC_deriv p hp).deriv]
      linarith [hlt_G1 p hp])
  have hC_pMin_pos : 0 < C g.pMin := by
    rw [← hC1]; exact hC_strictAnti hpMin_cc (by norm_num) hpMin_oo.2
  have hC_pMin_lt : C g.pMin < g.γ / g.β := by
    rw [hDp1 g.pMin hpMin_cc] at hsat
    exact_mod_cast hsat
  -- Slope -m of C at p_min, with m = G₁ - G'(p_min) > 0.
  set m : ℝ := G1 - deriv g.G g.pMin
  have hm_pos : 0 < m := sub_pos.mpr (hlt_G1 g.pMin hpMin_oo)
  set K : ℝ := g.γ / (g.β * m)
  have hK_pos : 0 < K := div_pos g.hγ (mul_pos g.hβ hm_pos)
  -- Supporting-hyperplane lower bound for C at p_min: m (p_min - p) ≤ C(p) - C(p_min).
  have hC_lower : ∀ p ∈ Icc (0 : ℝ) 1, m * (g.pMin - p) ≤ C p - C g.pMin := by
    intro p hp
    have hb : 0 ≤ bregmanInt g.G p g.pMin := bregmanInt_nonneg hA1 hp hpMin_oo
    unfold bregmanInt at hb
    dsimp only [C, m]
    linarith
  -- λ_sat ∈ (0, 1).
  set lsat : ℝ := lambdaSat g D
  have hlsat_eq : lsat = g.β * C g.pMin / g.γ := by
    change g.β * (D g.pMin 1).toReal / g.γ = g.β * C g.pMin / g.γ
    have hD_eq : D g.pMin 1 = (C g.pMin : EReal) := hDp1 g.pMin hpMin_cc
    rw [hD_eq, EReal.toReal_coe]
  have hlsat_pos : 0 < lsat := by
    rw [hlsat_eq]; exact div_pos (mul_pos g.hβ hC_pMin_pos) g.hγ
  have hlsat_lt_one : lsat < 1 := by
    rw [hlsat_eq, div_lt_one g.hγ]
    have := (lt_div_iff₀ g.hβ).mp hC_pMin_lt
    linarith
  -- Step 2: upper bound M on f and strictly positive integral I = ∫_{p_min}^1 Π(p) f(p) dp.
  have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨pM, hpM_mem, hpM_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne g.hf_cont
  set M : ℝ := g.f pM
  have hM_pos : 0 < M := g.hf_pos pM hpM_mem
  have hf_le_M : ∀ p ∈ Icc (0 : ℝ) 1, g.f p ≤ M := fun p hp => hpM_max hp
  set I : ℝ := ∫ p in g.pMin..1, g.Pi p * g.f p
  have hI_cont : ContinuousOn (fun p => g.Pi p * g.f p) (Icc g.pMin 1) := by
    have hPi : ContinuousOn g.Pi (Icc g.pMin 1) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    exact hPi.mul (g.hf_cont.mono (Icc_subset_Icc hpMin_oo.1.le (le_refl 1)))
  have hI_pos : 0 < I := by
    rw [show I = ∫ p in g.pMin..1, g.Pi p * g.f p from rfl]
    apply intervalIntegral.integral_pos hpMin_oo.2 hI_cont
    · intro p hp
      have hPi_nn : 0 ≤ g.Pi p := mul_nonneg g.stake_pos.le (sub_nonneg.mpr hp.1.le)
      have hf_nn : 0 ≤ g.f p := (g.hf_pos p ⟨by linarith [hpMin_oo.1, hp.1], hp.2⟩).le
      exact mul_nonneg hPi_nn hf_nn
    · refine ⟨(g.pMin + 1) / 2, ⟨by linarith [hpMin_oo.2], by linarith [hpMin_oo.2]⟩, ?_⟩
      have hPi_p : 0 < g.Pi ((g.pMin + 1) / 2) :=
        mul_pos g.stake_pos (by linarith [hpMin_oo.2])
      have hf_p : 0 < g.f ((g.pMin + 1) / 2) :=
        g.hf_pos _ ⟨by linarith [hpMin_oo.1], by linarith [hpMin_oo.2]⟩
      exact mul_pos hPi_p hf_p
  -- Step 3: choose small δ > 0 and set λ = λ_sat + δ ∈ (λ_sat, 1).
  set δ : ℝ := min ((1 - lsat) / 2) (I / (g.stake * M * K ^ 2))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (div_pos hI_pos (mul_pos (mul_pos g.stake_pos hM_pos) (sq_pos_of_pos hK_pos)))
  have hδ_le_1 : δ ≤ (1 - lsat) / 2 := min_le_left _ _
  have hδ_le_2 : δ ≤ I / (g.stake * M * K ^ 2) := min_le_right _ _
  set lam : ℝ := lsat + δ
  have hlam_pos : 0 < lam := by linarith
  have hlam_lt_one : lam < 1 := by linarith
  -- Lower bound p₀ := max(0, p_min - K δ) so every approved type satisfies p₀ ≤ p.
  set p0 : ℝ := max 0 (g.pMin - K * δ)
  have hp0_nn : 0 ≤ p0 := le_max_left _ _
  have hp0_lt : p0 < g.pMin := max_lt hpMin_oo.1 (by nlinarith [hK_pos, hδ_pos])
  -- Admissibility of q_lam (inline without sorry using hC1).
  have hqSat_adm : admissible g D (qSat g D) := by
    change admissible g D (qStep lsat)
    refine ⟨fun r _ => by unfold qStep; split_ifs <;> constructor <;> linarith, ?_⟩
    intro p hp
    by_cases h : g.β * C p ≤ g.γ * lsat
    · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro r' hr'
      by_cases h1 : r' = 1
      · rw [h1]
      · exact le_trans (agentObj_step_le_zero g hA1 hD lsat hp ⟨hr'.1, lt_of_le_of_ne hr'.2 h1⟩)
          (by rw [agentObj_step_one g C hDp1 lsat hp]; exact_mod_cast sub_nonneg.mpr h)
    · push_neg at h
      have hp_lt : p < 1 := by
        by_contra hc; push_neg at hc
        have hp1 : p = 1 := le_antisymm hp.2 hc
        rw [hp1, hC1, mul_zero] at h
        linarith [mul_pos g.hγ hlsat_pos]
      refine ⟨p, hp, ?_⟩
      intro r' hr'
      rw [agentObj_step_self g hA1 hD lsat ⟨hp.1, hp_lt⟩]
      by_cases h1 : r' = 1
      · rw [h1, agentObj_step_one g C hDp1 lsat hp]
        exact_mod_cast (le_of_lt (sub_neg.mpr h))
      · exact agentObj_step_le_zero g hA1 hD lsat hp ⟨hr'.1, lt_of_le_of_ne hr'.2 h1⟩
  have hqLam_adm : admissible g D (qStep lam) := by
    refine ⟨fun r _ => by unfold qStep; split_ifs <;> constructor <;> linarith, ?_⟩
    intro p hp
    by_cases h : g.β * C p ≤ g.γ * lam
    · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro r' hr'
      by_cases h1 : r' = 1
      · rw [h1]
      · exact le_trans (agentObj_step_le_zero g hA1 hD lam hp ⟨hr'.1, lt_of_le_of_ne hr'.2 h1⟩)
          (by rw [agentObj_step_one g C hDp1 lam hp]; exact_mod_cast sub_nonneg.mpr h)
    · push_neg at h
      have hp_lt : p < 1 := by
        by_contra hc; push_neg at hc
        have hp1 : p = 1 := le_antisymm hp.2 hc
        rw [hp1, hC1, mul_zero] at h
        linarith [mul_pos g.hγ hlam_pos]
      refine ⟨p, hp, ?_⟩
      intro r' hr'
      rw [agentObj_step_self g hA1 hD lam ⟨hp.1, hp_lt⟩]
      by_cases h1 : r' = 1
      · rw [h1, agentObj_step_one g C hDp1 lam hp]
        exact_mod_cast (le_of_lt (sub_neg.mpr h))
      · exact agentObj_step_le_zero g hA1 hD lam hp ⟨hr'.1, lt_of_le_of_ne hr'.2 h1⟩
  -- Characterize τ(q_sat) and τ(q_λ).
  have htau_sat : ∀ p ∈ Icc (0 : ℝ) 1,
      tau g D (qSat g D) p = if g.pMin ≤ p then lsat else 0 := by
    intro p hp
    rw [show qSat g D = qStep lsat from rfl, tau_step g hA1 hD C hDp1 hC1 hlsat_pos hp]
    have hCp : g.β * C g.pMin = g.γ * lsat := by
      rw [hlsat_eq]; field_simp [ne_of_gt g.hγ]
    by_cases h : g.pMin ≤ p
    · rw [if_pos h, if_pos]
      have hle : C p ≤ C g.pMin := hC_strictAnti.antitoneOn hpMin_cc hp h
      nlinarith [g.hβ]
    · rw [if_neg h, if_neg]
      push_neg at h
      have hlt : C g.pMin < C p := hC_strictAnti hp hpMin_cc h
      nlinarith [g.hβ]
  have htau_lam_eq : ∀ p ∈ Icc (0 : ℝ) 1,
      tau g D (qStep lam) p = if g.β * C p ≤ g.γ * lam then lam else 0 :=
    fun p hp => tau_step g hA1 hD C hDp1 hC1 hlam_pos hp
  -- Every approved type satisfies p0 ≤ p.
  have happroved_ge : ∀ p ∈ Icc (0 : ℝ) 1, g.β * C p ≤ g.γ * lam → p0 ≤ p := by
    intro p hp hle
    refine max_le hp.1 ?_
    have hCp : g.β * C g.pMin = g.γ * lsat := by
      rw [hlsat_eq]; field_simp [ne_of_gt g.hγ]
    have hdiff : C p - C g.pMin ≤ g.γ / g.β * δ := by
      have : g.β * (C p - C g.pMin) ≤ g.γ * δ := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ g.hβ]
      linarith
    have hm_le := hC_lower p hp
    have : g.pMin - p ≤ K * δ := by
      dsimp only [K]
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos g.hβ hm_pos)]
      have hmul : (C p - C g.pMin) * g.β ≤ g.γ * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ g.hβ] at hdiff; exact hdiff
      have h1 : g.β * (m * (g.pMin - p)) ≤ g.β * (C p - C g.pMin) :=
        mul_le_mul_of_nonneg_left hm_le g.hβ.le
      linarith
    linarith
  -- Some non-empty open interval (p1, p_min) is approved by q_λ.
  have hC_pMin_strict : g.β * C g.pMin < g.γ * lam := by
    have hCp : g.β * C g.pMin = g.γ * lsat := by
      rw [hlsat_eq]; field_simp [ne_of_gt g.hγ]
    linarith [mul_pos g.hγ hδ_pos]
  have hcont_at : ContinuousWithinAt (fun p => g.β * C p) (Icc 0 1) g.pMin :=
    (continuousOn_const.mul hC_cont) g.pMin hpMin_cc
  have hmem_app : {p : ℝ | g.β * C p < g.γ * lam} ∈ nhdsWithin g.pMin (Icc 0 1) :=
    hcont_at.eventually (isOpen_Iio.mem_nhds hC_pMin_strict)
  rw [Metric.mem_nhdsWithin_iff] at hmem_app
  obtain ⟨ε, hε_pos, hε_ball⟩ := hmem_app
  set p1 : ℝ := max p0 (g.pMin - ε / 2)
  have hp1_lt : p1 < g.pMin := max_lt hp0_lt (by linarith)
  have hp1_nn : 0 ≤ p1 := le_trans hp0_nn (le_max_left _ _)
  -- Step 4: welfare lower bound W(q_λ) - W(q_sat) ≥ δ I - (1/2) A M K^2 δ^2 > 0.
  have hPf_cont : ContinuousOn (fun p => g.Pi p * g.f p) (Icc 0 1) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn.mul g.hf_cont
  -- Split integrals cleanly to conclude W(q_sat) < W(q_λ).
  refine ⟨qStep lam, p1, hqLam_adm, hp1_nn, hp1_lt, ?_, ?_⟩
  · intro p hp
    have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨le_trans hp1_nn hp.1.le, le_trans hp.2.le hpMin_oo.2.le⟩
    rw [htau_lam_eq p hp_cc]
    have hdist : dist p g.pMin < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hp.2)]
      have : g.pMin - ε / 2 ≤ p1 := le_max_right _ _
      linarith [hp.1]
    have hlt : g.β * C p < g.γ * lam := hε_ball ⟨hdist, hp_cc⟩
    rw [if_pos hlt.le]
    exact hlam_pos
  · -- Compute W(q_sat) and bound W(q_λ) from below.
    have hW_sat : welfare g D (qSat g D) = g.u_d + lsat * I := by
      unfold welfare
      congr 1
      have h1 : IntervalIntegrable (fun p => tau g D (qSat g D) p * g.Pi p * g.f p)
          volume 0 g.pMin := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ g.pMin} = 0)] with p hpne hmem
        rw [uIoc_of_le hpMin_oo.1.le] at hmem
        have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.le, le_trans hmem.2 hpMin_oo.2.le⟩
        have hlt : p < g.pMin := lt_of_le_of_ne hmem.2 hpne
        simp [htau_sat p hp_cc, not_le.mpr hlt]
      have h2 : IntervalIntegrable (fun p => tau g D (qSat g D) p * g.Pi p * g.f p)
          volume g.pMin 1 := by
        have hc : IntervalIntegrable (fun p => lsat * (g.Pi p * g.f p)) volume g.pMin 1 :=
          ContinuousOn.intervalIntegrable_of_Icc hpMin_oo.2.le
            ((hPf_cont.mono (Icc_subset_Icc hpMin_oo.1.le (le_refl 1))).const_mul lsat)
        refine hc.congr ?_
        intro p hp
        rw [uIoc_of_le hpMin_oo.2.le] at hp
        have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨le_trans hpMin_oo.1.le hp.1.le, hp.2⟩
        simp [htau_sat p hp_cc, hp.1.le, mul_assoc]
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hleft : ∫ p in (0 : ℝ)..g.pMin, tau g D (qSat g D) p * g.Pi p * g.f p = 0 := by
        rw [intervalIntegral.integral_of_le hpMin_oo.1.le]
        have hae : ∀ᵐ p ∂volume, p ∈ Ioc (0 : ℝ) g.pMin →
            tau g D (qSat g D) p * g.Pi p * g.f p = 0 := by
          filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ g.pMin} = 0)] with p hpne hmem
          have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.le, le_trans hmem.2 hpMin_oo.2.le⟩
          have hlt : p < g.pMin := lt_of_le_of_ne hmem.2 hpne
          simp [htau_sat p hp_cc, not_le.mpr hlt]
        rw [setIntegral_congr_ae measurableSet_Ioc hae]; simp
      have hright : ∫ p in g.pMin..1, tau g D (qSat g D) p * g.Pi p * g.f p = lsat * I := by
        have hcongr : ∫ p in g.pMin..1, tau g D (qSat g D) p * g.Pi p * g.f p =
            ∫ p in g.pMin..1, lsat * (g.Pi p * g.f p) := by
          apply intervalIntegral.integral_congr
          intro p hp
          rw [uIcc_of_le hpMin_oo.2.le] at hp
          have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨le_trans hpMin_oo.1.le hp.1, hp.2⟩
          simp [htau_sat p hp_cc, hp.1, mul_assoc]
        rw [hcongr, intervalIntegral.integral_const_mul]
      rw [hleft, hright, zero_add]
    have hW_lam : welfare g D (qStep lam) ≥ g.u_d + lam * I - (1 / 2) * g.stake * M * K ^ 2 * δ ^ 2 := by
      -- Let pstar be the exact lowest approved type under q_λ.
      set S : Set ℝ := {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ g.β * C p ≤ g.γ * lam}
      have hS_ne : S.Nonempty := ⟨g.pMin, hpMin_cc, hC_pMin_strict.le⟩
      have hS_bdd : BddBelow S := ⟨0, fun p hp => hp.1.1⟩
      have hS_closed : IsClosed S := by
        have hcont_bC : ContinuousOn (fun p => g.β * C p) (Icc 0 1) := continuousOn_const.mul hC_cont
        exact hcont_bC.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      set pstar : ℝ := sInf S
      have hpstar_mem : pstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hpstar_cc : pstar ∈ Icc (0 : ℝ) 1 := hpstar_mem.1
      have hpstar_ge_p0 : p0 ≤ pstar := happroved_ge pstar hpstar_cc hpstar_mem.2
      have hpstar_le_pMin : pstar ≤ g.pMin := csInf_le hS_bdd ⟨hpMin_cc, hC_pMin_strict.le⟩
      have htau_lam_step : ∀ p ∈ Icc (0 : ℝ) 1,
          tau g D (qStep lam) p = if pstar ≤ p then lam else 0 := by
        intro p hp
        rw [htau_lam_eq p hp]
        by_cases h : pstar ≤ p
        · rw [if_pos h, if_pos]
          have hle : C p ≤ C pstar := hC_strictAnti.antitoneOn hpstar_cc hp h
          nlinarith [g.hβ, hpstar_mem.2]
        · rw [if_neg h, if_neg]
          intro happ
          exact h (csInf_le hS_bdd ⟨hp, happ⟩)
      unfold welfare
      have h1 : IntervalIntegrable (fun p => tau g D (qStep lam) p * g.Pi p * g.f p)
          volume 0 pstar := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ pstar} = 0)] with p hpne hmem
        rw [uIoc_of_le hpstar_cc.1] at hmem
        have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.le, le_trans hmem.2 hpstar_cc.2⟩
        have hlt : p < pstar := lt_of_le_of_ne hmem.2 hpne
        simp [htau_lam_step p hp_cc, not_le.mpr hlt]
      have h2 : IntervalIntegrable (fun p => tau g D (qStep lam) p * g.Pi p * g.f p)
          volume pstar g.pMin := by
        have hc : IntervalIntegrable (fun p => lam * (g.Pi p * g.f p)) volume pstar g.pMin :=
          ContinuousOn.intervalIntegrable_of_Icc hpstar_le_pMin
            ((hPf_cont.mono (Icc_subset_Icc hpstar_cc.1 hpMin_oo.2.le)).const_mul lam)
        refine hc.congr ?_
        intro p hp
        rw [uIoc_of_le hpstar_le_pMin] at hp
        have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨le_trans hpstar_cc.1 hp.1.le, le_trans hp.2 hpMin_oo.2.le⟩
        simp [htau_lam_step p hp_cc, hp.1.le, mul_assoc]
      have h3 : IntervalIntegrable (fun p => tau g D (qStep lam) p * g.Pi p * g.f p)
          volume g.pMin 1 := by
        have hc : IntervalIntegrable (fun p => lam * (g.Pi p * g.f p)) volume g.pMin 1 :=
          ContinuousOn.intervalIntegrable_of_Icc hpMin_oo.2.le
            ((hPf_cont.mono (Icc_subset_Icc hpMin_oo.1.le (le_refl 1))).const_mul lam)
        refine hc.congr ?_
        intro p hp
        rw [uIoc_of_le hpMin_oo.2.le] at hp
        have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨le_trans hpMin_oo.1.le hp.1.le, hp.2⟩
        simp [htau_lam_step p hp_cc, le_trans hpstar_le_pMin hp.1.le, mul_assoc]
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
          ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hleft : ∫ p in (0 : ℝ)..pstar, tau g D (qStep lam) p * g.Pi p * g.f p = 0 := by
        rw [intervalIntegral.integral_of_le hpstar_cc.1]
        have hae : ∀ᵐ p ∂volume, p ∈ Ioc (0 : ℝ) pstar →
            tau g D (qStep lam) p * g.Pi p * g.f p = 0 := by
          filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ pstar} = 0)] with p hpne hmem
          have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.le, le_trans hmem.2 hpstar_cc.2⟩
          have hlt : p < pstar := lt_of_le_of_ne hmem.2 hpne
          simp [htau_lam_step p hp_cc, not_le.mpr hlt]
        rw [setIntegral_congr_ae measurableSet_Ioc hae]; simp
      have hright : ∫ p in g.pMin..1, tau g D (qStep lam) p * g.Pi p * g.f p = lam * I := by
        have hcongr : ∫ p in g.pMin..1, tau g D (qStep lam) p * g.Pi p * g.f p =
            ∫ p in g.pMin..1, lam * (g.Pi p * g.f p) := by
          apply intervalIntegral.integral_congr
          intro p hp
          rw [uIcc_of_le hpMin_oo.2.le] at hp
          have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨le_trans hpMin_oo.1.le hp.1, hp.2⟩
          simp [htau_lam_step p hp_cc, le_trans hpstar_le_pMin hp.1, mul_assoc]
        rw [hcongr, intervalIntegral.integral_const_mul]
      have hmid : ∫ p in pstar..g.pMin, tau g D (qStep lam) p * g.Pi p * g.f p ≥
          -(1 / 2) * g.stake * M * K ^ 2 * δ ^ 2 := by
        have hcongr : ∫ p in pstar..g.pMin, tau g D (qStep lam) p * g.Pi p * g.f p =
            ∫ p in pstar..g.pMin, lam * (g.Pi p * g.f p) := by
          apply intervalIntegral.integral_congr
          intro p hp
          rw [uIcc_of_le hpstar_le_pMin] at hp
          have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨le_trans hpstar_cc.1 hp.1, le_trans hp.2 hpMin_oo.2.le⟩
          simp [htau_lam_step p hp_cc, hp.1, mul_assoc]
        rw [hcongr]
        have hlin_int : ∫ p in pstar..g.pMin, -g.stake * M * (g.pMin - p) =
            -(1 / 2) * g.stake * M * (g.pMin - pstar) ^ 2 := by
          have hd : ∀ p ∈ uIcc pstar g.pMin,
              HasDerivAt (fun x : ℝ => (1 / 2) * g.stake * M * (g.pMin - x) ^ 2)
                (-g.stake * M * (g.pMin - p)) p := by
            intro p _
            have h1' : HasDerivAt (fun x : ℝ => g.pMin - x) (-1) p :=
              (hasDerivAt_id p).const_sub g.pMin
            have h2' : HasDerivAt (fun x : ℝ => (g.pMin - x) ^ 2) (2 * (g.pMin - p) ^ 1 * (-1)) p :=
              h1'.pow 2
            convert h2'.const_mul ((1 / 2) * g.stake * M) using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
          ring
        have hpw : ∫ p in pstar..g.pMin, -g.stake * M * (g.pMin - p) ≤
            ∫ p in pstar..g.pMin, lam * (g.Pi p * g.f p) := by
          apply intervalIntegral.integral_mono_on hpstar_le_pMin
            ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
            (ContinuousOn.intervalIntegrable_of_Icc hpstar_le_pMin
              ((hPf_cont.mono (Icc_subset_Icc hpstar_cc.1 hpMin_oo.2.le)).const_mul lam))
          intro p hp
          have hp_cc : p ∈ Icc (0 : ℝ) 1 := ⟨le_trans hpstar_cc.1 hp.1, le_trans hp.2 hpMin_oo.2.le⟩
          have hfM : g.f p ≤ M := hf_le_M p hp_cc
          have hf0 : 0 ≤ g.f p := (g.hf_pos p hp_cc).le
          have hst : 0 ≤ g.stake * (g.pMin - p) := mul_nonneg g.stake_pos.le (sub_nonneg.mpr hp.2)
          have hPi_eq : g.Pi p = -g.stake * (g.pMin - p) := by unfold OversightGame.Pi; ring
          rw [hPi_eq]
          change -g.stake * M * (g.pMin - p) ≤ lam * (-g.stake * (g.pMin - p) * g.f p)
          have h1 : g.stake * (g.pMin - p) * g.f p ≤ g.stake * (g.pMin - p) * M :=
            mul_le_mul_of_nonneg_left hfM hst
          have h2 : lam * (g.stake * (g.pMin - p) * g.f p) ≤ g.stake * (g.pMin - p) * M :=
            le_trans (mul_le_of_le_one_left (mul_nonneg hst hf0) hlam_lt_one.le) h1
          linarith
        have hgap : g.pMin - pstar ≤ K * δ := by
          have : g.pMin - K * δ ≤ pstar := le_trans (le_max_right _ _) hpstar_ge_p0
          linarith
        have hgap_sq : (g.pMin - pstar) ^ 2 ≤ K ^ 2 * δ ^ 2 := by
          have hnn1 : 0 ≤ g.pMin - pstar := sub_nonneg.mpr hpstar_le_pMin
          have hnn2 : 0 ≤ K * δ := mul_nonneg hK_pos.le hδ_pos.le
          calc (g.pMin - pstar) ^ 2 ≤ (K * δ) ^ 2 := pow_le_pow_left₀ hnn1 hgap 2
            _ = K ^ 2 * δ ^ 2 := by ring
        have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * g.stake * M :=
          mul_nonneg (mul_nonneg (by norm_num) g.stake_pos.le) hM_pos.le
        have hbound : -(1 / 2) * g.stake * M * K ^ 2 * δ ^ 2 ≤
            -(1 / 2) * g.stake * M * (g.pMin - pstar) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hgap_sq hcoef_nn
          linarith
        linarith [hlin_int, hpw, hbound]
      linarith [hleft, hmid, hright]
    have hcalc : (1 / 2) * g.stake * M * K ^ 2 * δ ^ 2 < δ * I := by
      have hden_pos : 0 < g.stake * M * K ^ 2 :=
        mul_pos (mul_pos g.stake_pos hM_pos) (sq_pos_of_pos hK_pos)
      have hmul : g.stake * M * K ^ 2 * δ ≤ I := (le_div_iff₀' hden_pos).mp hδ_le_2
      have hstep : g.stake * M * K ^ 2 * δ ^ 2 ≤ δ * I := by
        calc g.stake * M * K ^ 2 * δ ^ 2 = δ * (g.stake * M * K ^ 2 * δ) := by ring
          _ ≤ δ * I := mul_le_mul_of_nonneg_left hmul hδ_pos.le
      have hpos : 0 < δ * I := mul_pos hδ_pos hI_pos
      linarith
    linarith [hW_sat, hW_lam]

#print axioms qsat_never_optimal

end LovenTarkomaQSatGeneral
