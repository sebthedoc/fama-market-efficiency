import Mathlib

/-! # Sancetta (2018), eq. (18) — Stationarity (Step 2: deterministic flow)

Deterministic part of Theorem 1 from `PROOF.md`:
- The scalar ODE `du/dH = -(a/b)(1 - c/u)` for `a, b, c > 0`, `u ≥ c`, `H ≥ 0`.
- Exact closed-form solution via `Ψ c x = x + c * log x` and its inverse `ΨInv c : ℝ → ℝ`,
  since separating variables gives `u / (u - c) du = -(a/b) dH`, i.e.,
  `(u - c) + c * log (u - c) = (u₀ - c) + c * log (u₀ - c) - (a/b) H`.
- The one-step map `phi a c b u E = flow a c b u E + 1`.
- Facts (A), (B), (C) from `PROOF.md`.

No `sorry`, no custom axioms, no `native_decide`.
-/

noncomputable section

open Filter Topology Set MeasureTheory

namespace Sancetta2018

/-! ## Auxiliary bijection `Ψ c x = x + c * log x` on `(0, ∞) → ℝ` -/

def psi (c x : ℝ) : ℝ := x + c * Real.log x

lemma psi_hasDerivAt {c x : ℝ} (hx : 0 < x) :
    HasDerivAt (psi c) (1 + c / x) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx)
  have h := (hasDerivAt_id x).add (hlog.const_mul c)
  exact h.congr_deriv (by ring)

lemma psi_strictMonoOn {c : ℝ} (hc : 0 < c) : StrictMonoOn (psi c) (Ioi 0) := by
  intro x hx y hy hxy
  unfold psi
  have hlog : Real.log x < Real.log y := Real.log_lt_log hx hxy
  nlinarith

lemma psi_continuousOn (c : ℝ) : ContinuousOn (psi c) (Ioi 0) := by
  unfold psi
  refine continuousOn_id.add (continuousOn_const.mul ?_)
  exact Real.continuousOn_log.mono fun x hx => ne_of_gt hx

lemma psi_tendsto_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (psi c) (𝓝[>] 0) atBot := by
  unfold psi
  have h1 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h2 : Tendsto (fun x : ℝ => c * Real.log x) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot hc
  exact h1.add_atBot h2

lemma psi_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (psi c) atTop atTop := by
  unfold psi
  have h1 : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have h2 : Tendsto (fun x : ℝ => c * Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hc
  exact h1.atTop_add_atTop h2

lemma psi_surjOn {c : ℝ} (hc : 0 < c) : SurjOn (psi c) (Ioi 0) univ := by
  intro y _
  have hbot := (psi_tendsto_atBot hc).eventually (eventually_lt_atBot y)
  have htop := (psi_tendsto_atTop hc).eventually (eventually_gt_atTop y)
  obtain ⟨l, hl0, hly⟩ : ∃ l > 0, psi c l < y := by
    have : ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ psi c x < y :=
      (eventually_mem_nhdsWithin).and hbot
    obtain ⟨l, hl0, hly⟩ := this.exists
    exact ⟨l, hl0, hly⟩
  obtain ⟨r, hlr, hry⟩ : ∃ r, l ≤ r ∧ y < psi c r := by
    have : ∀ᶠ x in atTop, l ≤ x ∧ y < psi c x :=
      (eventually_ge_atTop l).and htop
    obtain ⟨r, hlr, hry⟩ := this.exists
    exact ⟨r, hlr, hry⟩
  have hcont : ContinuousOn (psi c) (Icc l r) :=
    (psi_continuousOn c).mono fun x hx => lt_of_lt_of_le hl0 hx.1
  have hy_mem : y ∈ Icc (psi c l) (psi c r) := ⟨le_of_lt hly, le_of_lt hry⟩
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hlr hcont hy_mem
  exact ⟨x, lt_of_lt_of_le hl0 hx.1, hxy⟩

/-- Order-preserving bijection `(0, ∞) ≃o ℝ` given by `x ↦ x + c * log x`. -/
def psiOrderIso (c : ℝ) (hc : 0 < c) : Ioi (0 : ℝ) ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x : Ioi (0 : ℝ) => psi c x.1)
    (fun x y hxy => psi_strictMonoOn hc x.2 y.2 hxy)
    (fun y => by
      obtain ⟨x, hx, hxy⟩ := psi_surjOn hc (mem_univ y)
      exact ⟨⟨x, hx⟩, hxy⟩)

def psiInv (c : ℝ) (hc : 0 < c) (y : ℝ) : ℝ :=
  ((psiOrderIso c hc).symm y).1

lemma psiInv_pos {c : ℝ} (hc : 0 < c) (y : ℝ) : 0 < psiInv c hc y :=
  ((psiOrderIso c hc).symm y).2

lemma psi_psiInv {c : ℝ} (hc : 0 < c) (y : ℝ) : psi c (psiInv c hc y) = y :=
  congr_arg id ((psiOrderIso c hc).apply_symm_apply y)

lemma psiInv_psi {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    psiInv c hc (psi c x) = x :=
  congr_arg Subtype.val ((psiOrderIso c hc).symm_apply_apply ⟨x, hx⟩)

lemma psiInv_strictMono {c : ℝ} (hc : 0 < c) : StrictMono (psiInv c hc) :=
  fun _ _ hy => (psiOrderIso c hc).symm.strictMono hy

lemma psiInv_continuous {c : ℝ} (hc : 0 < c) : Continuous (psiInv c hc) :=
  continuous_subtype_val.comp (psiOrderIso c hc).symm.toHomeomorph.continuous

lemma psiInv_tendsto_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (psiInv c hc) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atBot]
  refine ⟨psi c (ε / 2), fun y hy => ?_⟩
  have hpos : 0 < psiInv c hc y := psiInv_pos hc y
  have hle : psiInv c hc y ≤ ε / 2 := by
    have := (psiInv_strictMono hc).monotone hy
    rwa [psiInv_psi hc (by positivity : 0 < ε / 2)] at this
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  linarith

lemma psiInv_hasDerivAt {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (psiInv c hc) (1 + c / psiInv c hc y)⁻¹ y := by
  have hx : 0 < psiInv c hc y := psiInv_pos hc y
  have hderiv_pos : 0 < 1 + c / psiInv c hc y := by positivity
  refine HasDerivAt.of_local_left_inverse (psiInv_continuous hc).continuousAt
    (psi_hasDerivAt hx) (ne_of_gt hderiv_pos) ?_
  exact Eventually.of_forall fun z => psi_psiInv hc z

/-! ## The flow of `du/dH = -(a/b)(1 - c/u)` and the map `phi` -/

def flow (a c : ℝ) (hc : 0 < c) (b u E : ℝ) : ℝ :=
  if u ≤ c then c else c + psiInv c hc (psi c (u - c) - (a / b) * E)

def phi (a c : ℝ) (hc : 0 < c) (b u E : ℝ) : ℝ :=
  flow a c hc b u E + 1

lemma flow_eq_c_of_le {a c : ℝ} (hc : 0 < c) {b u E : ℝ} (hu : u ≤ c) :
    flow a c hc b u E = c := by
  simp [flow, hu]

lemma flow_ge_c {a c : ℝ} (hc : 0 < c) (b u E : ℝ) :
    c ≤ flow a c hc b u E := by
  unfold flow
  split_ifs
  · exact le_rfl
  · linarith [psiInv_pos hc (psi c (u - c) - (a / b) * E)]

lemma flow_gt_c {a c : ℝ} (hc : 0 < c) {b u E : ℝ} (hu : c < u) :
    c < flow a c hc b u E := by
  unfold flow
  rw [ite_eq_right (not_le_of_gt hu)]
  linarith [psiInv_pos hc (psi c (u - c) - (a / b) * E)]

lemma phi_at_c {a c : ℝ} (hc : 0 < c) (b E : ℝ) :
    phi a c hc b c E = c + 1 := by
  simp [phi, flow]

lemma flow_zero_time {a c : ℝ} (hc : 0 < c) {b u : ℝ} (hu : c ≤ u) :
    flow a c hc b u 0 = u := by
  unfold flow
  split_ifs with h
  · linarith
  · have hpos : 0 < u - c := by linarith
    simp [psiInv_psi hc hpos]

lemma flow_add_time {a c : ℝ} (hc : 0 < c) (b u E₁ E₂ : ℝ) :
    flow a c hc b (flow a c hc b u E₁) E₂ = flow a c hc b u (E₁ + E₂) := by
  unfold flow
  by_cases hu : u ≤ c
  · simp [hu]
  · have hpos : 0 < psiInv c hc (psi c (u - c) - (a / b) * E₁) := psiInv_pos hc _
    have hnot : ¬ (c + psiInv c hc (psi c (u - c) - (a / b) * E₁) ≤ c) := by linarith
    simp only [hu, ite_false, hnot, add_sub_cancel_left, psi_psiInv hc]
    congr 2
    ring

/-- The flow satisfies the exact ODE `du/dH = -(a/b)(1 - c/u)` for every `u > c`. -/
theorem flow_hasDerivAt {a c : ℝ} (hc : 0 < c) {b u : ℝ} (hu : c < u) (H : ℝ) :
    HasDerivAt (fun s => flow a c hc b u s)
      (-(a / b) * (1 - c / flow a c hc b u H)) H := by
  have heq : (fun s => flow a c hc b u s) =
      (fun s => c + psiInv c hc (psi c (u - c) - (a / b) * s)) := by
    funext s; unfold flow; rw [ite_eq_right (not_le_of_gt hu)]
  rw [heq]
  have hinner : HasDerivAt (fun s => psi c (u - c) - (a / b) * s) (-(a / b)) H := by
    have h := (hasDerivAt_const H (psi c (u - c))).sub ((hasDerivAt_id H).const_mul (a / b))
    exact by simpa [Pi.sub_def] using h
  have hcomp : HasDerivAt (fun s => c + psiInv c hc (psi c (u - c) - (a / b) * s))
      ((1 + c / psiInv c hc (psi c (u - c) - (a / b) * H))⁻¹ * (-(a / b))) H := by
    have h := (hasDerivAt_const H c).add ((psiInv_hasDerivAt hc _).comp H hinner)
    exact by simpa [Pi.add_def, Function.comp_def] using h
  refine hcomp.congr_deriv ?_
  set x : ℝ := psiInv c hc (psi c (u - c) - (a / b) * H)
  have hx : 0 < x := psiInv_pos hc _
  have hcx : c + x ≠ 0 := by linarith
  have hfx : flow a c hc b u H = c + x := by unfold flow; rw [ite_eq_right (not_le_of_gt hu)]
  rw [hfx]
  field_simp [ne_of_gt hx, hcx]
  ring

/-! ## Fact (A): `phi` is continuous and strictly increasing in `u` on `[c, ∞)` -/

theorem flow_strictMonoOn {a c : ℝ} (hc : 0 < c) (b E : ℝ) :
    StrictMonoOn (fun u => flow a c hc b u E) (Ici c) := by
  intro u hu v hv huv
  dsimp only
  by_cases huc : u ≤ c
  · have hvc : c < v := lt_of_le_of_lt (show c ≤ u from hu) huv
    rw [flow_eq_c_of_le hc huc]
    exact flow_gt_c hc hvc
  · have huc' : c < u := lt_of_not_ge huc
    have hvc' : c < v := lt_trans huc' huv
    dsimp only [flow]
    rw [ite_eq_right huc, ite_eq_right (not_le_of_gt hvc')]
    have hpsi : psi c (u - c) < psi c (v - c) :=
      psi_strictMonoOn hc (sub_pos.mpr huc') (sub_pos.mpr hvc') (sub_lt_sub_right huv c)
    linarith [psiInv_strictMono hc (show psi c (u - c) - (a / b) * E < psi c (v - c) - (a / b) * E by linarith)]

theorem phi_strictMonoOn {a c : ℝ} (hc : 0 < c) (b E : ℝ) :
    StrictMonoOn (fun u => phi a c hc b u E) (Ici c) :=
  fun _ hu _ hv huv => by
    change flow a c hc b _ E + 1 < flow a c hc b _ E + 1
    linarith [@flow_strictMonoOn a c hc b E _ hu _ hv huv]

theorem flow_continuousOn {a c : ℝ} (hc : 0 < c) (b E : ℝ) :
    ContinuousOn (fun u => flow a c hc b u E) (Ici c) := by
  intro u hu
  rcases eq_or_lt_of_le (show c ≤ u from hu) with rfl | huc
  · have hgt : Tendsto (fun v => flow a c hc b v E) (𝓝[>] c) (𝓝 c) := by
      have heq : (fun v => flow a c hc b v E) =ᶠ[𝓝[>] c]
          (fun v => c + psiInv c hc (psi c (v - c) - (a / b) * E)) := by
        filter_upwards [self_mem_nhdsWithin] with v hv
        unfold flow; rw [ite_eq_right (not_le_of_gt hv)]
      refine Tendsto.congr' heq.symm ?_
      have hsub : Tendsto (fun v : ℝ => v - c) (𝓝[>] c) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hid : Tendsto (fun v : ℝ => v) (𝓝[>] c) (𝓝 c) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          simpa [sub_self] using hid.sub (tendsto_const_nhds (x := c))
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact sub_pos.mpr (show c < v from hv)
      have hpsi_bot : Tendsto (fun v => psi c (v - c) - (a / b) * E) (𝓝[>] c) atBot := by
        have hcomp : Tendsto (fun v => psi c (v - c)) (𝓝[>] c) atBot :=
          (psi_tendsto_atBot hc).comp hsub
        simpa [sub_eq_add_neg] using hcomp.atBot_add (tendsto_const_nhds (x := -((a / b) * E)))
      simpa [add_zero] using (tendsto_const_nhds (x := c)).add ((psiInv_tendsto_atBot hc).comp hpsi_bot)
    have hcw : ContinuousWithinAt (fun v => flow a c hc b v E) (Ioi c) c := by
      rwa [ContinuousWithinAt, flow_eq_c_of_le hc le_rfl]
    exact (continuousWithinAt_Ioi_iff_Ici).mp hcw
  · have hcont : ContinuousAt (fun v => c + psiInv c hc (psi c (v - c) - (a / b) * E)) u := by
      have hpsi_c : Continuous (psiInv c hc) := psiInv_continuous hc
      have hsub : ContinuousAt (fun v : ℝ => v - c) u := continuousAt_id.sub continuousAt_const
      have hpsi_at : ContinuousAt (psi c) (u - c) :=
        (psi_continuousOn c).continuousAt (isOpen_Ioi.mem_nhds (sub_pos.mpr huc))
      have hcomp1 : ContinuousAt (fun v => psi c (v - c)) u :=
        ContinuousAt.comp (g := psi c) (f := fun v => v - c) hpsi_at hsub
      have hcomp2 : ContinuousAt (fun v => psi c (v - c) - (a / b) * E) u :=
        hcomp1.sub continuousAt_const
      exact continuousAt_const.add (hpsi_c.continuousAt.comp hcomp2)
    have heq : (fun v => flow a c hc b v E) =ᶠ[𝓝 u]
        (fun v => c + psiInv c hc (psi c (v - c) - (a / b) * E)) := by
      filter_upwards [isOpen_Ioi.mem_nhds huc] with v hv
      unfold flow; rw [ite_eq_right (not_le_of_gt hv)]
    exact (hcont.congr heq.symm).continuousWithinAt

theorem phi_continuousOn {a c : ℝ} (hc : 0 < c) (b E : ℝ) :
    ContinuousOn (fun u => phi a c hc b u E) (Ici c) :=
  (flow_continuousOn hc b E).add continuousOn_const

/-! ## Fact (B): Strict contraction `0 < phi u' - phi u < u' - u` for `E > 0` -/

theorem phi_contraction {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {b : ℝ} (hb : 0 < b)
    {u u' E : ℝ} (hu : c ≤ u) (huu' : u < u') (hE : 0 < E) :
    0 < phi a c hc b u' E - phi a c hc b u E ∧
      phi a c hc b u' E - phi a c hc b u E < u' - u := by
  have hΔ : 0 < (a / b) * E := mul_pos (div_pos ha hb) hE
  constructor
  · exact sub_pos.mpr (phi_strictMonoOn hc b E hu (hu.trans (le_of_lt huu')) huu')
  · simp only [phi]
    suffices h : flow a c hc b u' E - flow a c hc b u E < u' - u by linarith
    by_cases huc : u ≤ c
    · have hu_eq : u = c := le_antisymm huc hu
      rw [hu_eq, flow_eq_c_of_le hc le_rfl]
      unfold flow
      rw [ite_eq_right (not_le_of_gt (hu_eq ▸ huu'))]
      have hlt : psi c (u' - c) - (a / b) * E < psi c (u' - c) := by linarith
      have hinv := psiInv_strictMono hc hlt
      rw [psiInv_psi hc (sub_pos.mpr (hu_eq ▸ huu'))] at hinv
      linarith
    · have huc' : c < u := lt_of_not_ge huc
      have hu'c : c < u' := lt_trans huc' huu'
      unfold flow
      rw [ite_eq_right huc, if_neg (not_le_of_gt hu'c)]
      -- Let F(x) = psiInv(psi(x) - Δ) - x. Then F'(x) = (1 + c/x)/(1 + c/y) - 1 < 0.
      let Δ : ℝ := (a / b) * E
      let F : ℝ → ℝ := fun x => psiInv c hc (psi c x - Δ) - x
      have hF_deriv : ∀ x : ℝ, 0 < x →
          HasDerivAt F ((1 + c / psiInv c hc (psi c x - Δ))⁻¹ * (1 + c / x) - 1) x := by
        intro x hx
        have h1 : HasDerivAt (fun x => psi c x - Δ) (1 + c / x) x :=
          (psi_hasDerivAt hx).sub_const Δ
        have h2 : HasDerivAt (fun x => psiInv c hc (psi c x - Δ))
            ((1 + c / psiInv c hc (psi c x - Δ))⁻¹ * (1 + c / x)) x :=
          (psiInv_hasDerivAt hc _).comp x h1
        exact h2.sub (hasDerivAt_id x)
      have hF_neg : ∀ x : ℝ, 0 < x →
          (1 + c / psiInv c hc (psi c x - Δ))⁻¹ * (1 + c / x) - 1 < 0 := by
        intro x hx
        set y : ℝ := psiInv c hc (psi c x - Δ)
        have hy_pos : 0 < y := psiInv_pos hc _
        have hy_lt_x : y < x := by
          have := psiInv_strictMono hc (show psi c x - Δ < psi c x by linarith)
          rwa [psiInv_psi hc hx] at this
        have hden_pos : 0 < 1 + c / y := by positivity
        have hfrac_lt : c / x < c / y := div_lt_div_of_pos_left hc hy_pos hy_lt_x
        have hlt1 : 1 + c / x < 1 + c / y := by linarith
        have hinv_lt : (1 + c / y)⁻¹ * (1 + c / x) < 1 := by
          rw [← div_eq_inv_mul, div_lt_one hden_pos]
          exact hlt1
        linarith
      have hstrict : StrictAntiOn F (Ioi 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
        · intro x hx
          exact (hF_deriv x hx).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ioi] at hx
          rw [(hF_deriv x hx).deriv]
          exact hF_neg x hx
      have hlt : F (u' - c) < F (u - c) :=
        hstrict (sub_pos.mpr huc') (sub_pos.mpr hu'c) (sub_lt_sub_right huu' c)
      dsimp [F, Δ] at hlt
      linarith

/-! ## Fact (C): Linear lower and upper bounds on `phi` -/

theorem phi_lower_bound {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {b : ℝ} (hb : 0 < b)
    {u E : ℝ} (hE : 0 ≤ E) :
    u + 1 - a * E / b ≤ phi a c hc b u E := by
  have hΔ : 0 ≤ (a / b) * E := mul_nonneg (div_nonneg (le_of_lt ha) (le_of_lt hb)) hE
  change u + 1 - a * E / b ≤ flow a c hc b u E + 1
  have hrew : a * E / b = (a / b) * E := by ring
  rw [hrew]
  by_cases hu : u ≤ c
  · rw [flow_eq_c_of_le hc hu]; linarith
  · unfold flow
    rw [ite_eq_right hu]
    set x : ℝ := u - c
    set y : ℝ := psiInv c hc (psi c x - (a / b) * E)
    have hx : 0 < x := by linarith
    have hy : 0 < y := psiInv_pos hc _
    have hyx : y ≤ x := by
      have := (psiInv_strictMono hc).monotone (show psi c x - (a / b) * E ≤ psi c x by linarith)
      rwa [psiInv_psi hc hx] at this
    have hdiff : psi c x - psi c y = (a / b) * E := by
      rw [psi_psiInv hc]; ring
    unfold psi at hdiff
    have hlog : Real.log y ≤ Real.log x := Real.log_le_log hy hyx
    nlinarith

theorem phi_upper_bound {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {b : ℝ} (hb : 0 < b)
    {K u E : ℝ} (hK : c < K) (hE : 0 ≤ E) :
    phi a c hc b u E ≤ max (K + 1) (u + 1 - (1 - c / K) * a * E / b) := by
  have hΔ : 0 ≤ (a / b) * E := mul_nonneg (div_nonneg (le_of_lt ha) (le_of_lt hb)) hE
  have hθ : 0 < 1 - c / K := by
    have : c / K < 1 := (div_lt_one (lt_trans hc hK)).mpr hK
    linarith
  by_cases hle : flow a c hc b u E ≤ K
  · exact le_trans (by unfold phi; linarith) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hgt : K < flow a c hc b u E := lt_of_not_ge hle
    have huc : ¬ u ≤ c := fun h => by
      rw [flow_eq_c_of_le hc h] at hgt; linarith
    unfold phi flow
    rw [ite_eq_right huc]
    unfold flow at hgt
    rw [ite_eq_right huc] at hgt
    set x : ℝ := u - c
    set y : ℝ := psiInv c hc (psi c x - (a / b) * E)
    have hx : 0 < x := by linarith
    have hy : 0 < y := psiInv_pos hc _
    have hy_gt : K - c < y := by linarith
    have hyx : y ≤ x := by
      have := (psiInv_strictMono hc).monotone (show psi c x - (a / b) * E ≤ psi c x by linarith)
      rwa [psiInv_psi hc hx] at this
    have hdiff : (x - y) + c * Real.log (x / y) = (a / b) * E := by
      have h1 : psi c x - psi c y = (a / b) * E := by rw [psi_psiInv hc]; ring
      unfold psi at h1
      rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)]
      linarith
    have hlog_le : Real.log (x / y) ≤ (x - y) / y := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
      have h2 : x / y - 1 = (x - y) / y := by field_simp [ne_of_gt hy]
      linarith
    have hbound : (a / b) * E ≤ (x - y) * (1 + c / y) := by
      have : c * Real.log (x / y) ≤ c * ((x - y) / y) :=
        mul_le_mul_of_nonneg_left hlog_le (le_of_lt hc)
      have hrew : (x - y) + c * ((x - y) / y) = (x - y) * (1 + c / y) := by ring
      linarith
    have hcy : 1 + c / y ≤ (1 - c / K)⁻¹ := by
      have hK_pos : 0 < K := lt_trans hc hK
      have hKc_pos : 0 < K - c := sub_pos.mpr hK
      have h1 : c / y ≤ c / (K - c) := div_le_div_of_nonneg_left (le_of_lt hc) hKc_pos (le_of_lt hy_gt)
      have h2 : 1 + c / (K - c) = (1 - c / K)⁻¹ := by
        field_simp [ne_of_gt hK_pos, ne_of_gt hKc_pos]
        ring
      linarith
    have hxy_nn : 0 ≤ x - y := sub_nonneg.mpr hyx
    have hbound2 : (a / b) * E ≤ (x - y) * (1 - c / K)⁻¹ :=
      hbound.trans (mul_le_mul_of_nonneg_left hcy hxy_nn)
    have hfinal : (1 - c / K) * a * E / b ≤ x - y := by
      have h1 := mul_le_mul_of_nonneg_left hbound2 (le_of_lt hθ)
      have hrew : (1 - c / K) * ((x - y) * (1 - c / K)⁻¹) = x - y := by
        field_simp [ne_of_gt hθ]
      have hrew2 : (1 - c / K) * ((a / b) * E) = (1 - c / K) * a * E / b := by ring
      rw [hrew, hrew2] at h1
      exact h1
    linarith

/-! ## Step 3a: Pointwise Birkhoff ergodic theorem consequences (from `Maximal.lean`) -/

section Ergodic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma birkhoffAverage_succ_eq {T : Ω → Ω} {h : Ω → ℝ} (n : ℕ) (ω : Ω) :
    birkhoffAverage ℝ T h (n + 1) ω =
      (1 / (n + 1 : ℝ)) * h ω + ((n : ℝ) / (n + 1 : ℝ)) * birkhoffAverage ℝ T h n (T ω) := by
  unfold birkhoffAverage birkhoffSum
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn0, hn1]
    ring

lemma limsup_birkhoffAverage_invariant {T : Ω → Ω} {h : Ω → ℝ} (ω : Ω) :
    limsup (fun n => ((birkhoffAverage ℝ T h n ω : ℝ) : EReal)) atTop =
      limsup (fun n => ((birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) atTop := by
  rw [← limsup_nat_add (fun n => ((birkhoffAverage ℝ T h n ω : ℝ) : EReal)) 1]
  have hrew : (fun n : ℕ => ((birkhoffAverage ℝ T h (n + 1) ω : ℝ) : EReal)) =
      (fun n : ℕ => ((1 / (n + 1 : ℝ) * h ω + (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) := by
    funext n; rw [birkhoffAverage_succ_eq]
  rw [hrew]
  -- Compare with `limsup_n (A_n (T ω) : EReal)` using `1/(n+1) * h ω → 0` and `n/(n+1) → 1`
  apply le_antisymm
  · refine le_of_forall_gt fun a ha => ?_
    induction a using EReal.rec with
    | bot => exact absurd ha not_lt_bot
    | top =>
      obtain ⟨s, hs_lt⟩ : ∃ s : ℝ, limsup (fun n => ((birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) atTop < (s : EReal) := by
        cases hL : limsup (fun n => ((birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) atTop with
        | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
        | top => simp [hL] at ha
        | coe L => exact ⟨L + 1, by exact_mod_cast (by linarith : L < L + 1)⟩
      let r' : ℝ := s + 1
      have hev_A : ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ T h n (T ω) < s := by
        filter_upwards [eventually_lt_of_limsup_lt hs_lt] with n hn
        exact_mod_cast hn
      have hev_c : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) * h ω < 1 / 2 := by
        have h0 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) * h ω) atTop (𝓝 0) := by
          simpa [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (h ω)
        exact h0.eventually (Iio_mem_nhds (by norm_num))
      have hev_m : ∀ᶠ n : ℕ in atTop, |(1 / (n + 1 : ℝ)) * s| < 1 / 2 := by
        have h0 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) * s) atTop (𝓝 0) := by
          simpa [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const s
        have := h0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
        simpa [Real.dist_eq] using this
      have hev_lt : ∀ᶠ n : ℕ in atTop,
          ((1 / (n + 1 : ℝ) * h ω + (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal) ≤ (r' : EReal) := by
        filter_upwards [hev_A, hev_c, hev_m] with n hnA hnc hnm
        have hpos : (0 : ℝ) ≤ (n : ℝ) / (n + 1 : ℝ) := by positivity
        have h1 : (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) ≤ (n : ℝ) / (n + 1 : ℝ) * s :=
          mul_le_mul_of_nonneg_left (le_of_lt hnA) hpos
        have h2 : (n : ℝ) / (n + 1 : ℝ) * s = s - 1 / (n + 1 : ℝ) * s := by
          have : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [this]; ring
        have h3 : -(1 / (n + 1 : ℝ) * s) < 1 / 2 := by linarith [(abs_lt.mp hnm).1]
        exact_mod_cast (by linarith : 1 / (n + 1 : ℝ) * h ω + (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) ≤ r')
      exact lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) hev_lt) (EReal.coe_lt_top r')
    | coe r =>
      obtain ⟨s, hs_lt, hsr⟩ : ∃ s : ℝ, limsup (fun n => ((birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) atTop < (s : EReal) ∧ s < r := by
        cases hL : limsup (fun n => ((birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) atTop with
        | bot => exact ⟨r - 1, EReal.bot_lt_coe _, by linarith⟩
        | top => simp [hL] at ha
        | coe L =>
          have hLr : L < r := by exact_mod_cast (hL ▸ ha)
          exact ⟨(L + r) / 2, by exact_mod_cast (by linarith : L < (L + r) / 2), by linarith⟩
      let r' : ℝ := (r + s) / 2
      have hsr' : s < r' := by dsimp [r']; linarith
      have hr'r : r' < r := by dsimp [r']; linarith
      have hev_A : ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ T h n (T ω) < s := by
        have := eventually_lt_of_limsup_lt hs_lt
        filter_upwards [this] with n hn
        exact_mod_cast hn
      have hev_c : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) * h ω < (r' - s) / 2 := by
        have h0 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) * h ω) atTop (𝓝 0) := by
          simpa [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (h ω)
        exact h0.eventually (Iio_mem_nhds (by linarith))
      have hev_m : ∀ᶠ n : ℕ in atTop, |(1 / (n + 1 : ℝ)) * s| < (r' - s) / 2 := by
        have h0 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) * s) atTop (𝓝 0) := by
          simpa [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const s
        have := h0.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < (r' - s) / 2))
        simpa [Real.dist_eq] using this
      have hev_lt : ∀ᶠ n : ℕ in atTop,
          ((1 / (n + 1 : ℝ) * h ω + (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal) ≤ (r' : EReal) := by
        filter_upwards [hev_A, hev_c, hev_m] with n hnA hnc hnm
        have hpos : (0 : ℝ) ≤ (n : ℝ) / (n + 1 : ℝ) := by positivity
        have h1 : (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) ≤ (n : ℝ) / (n + 1 : ℝ) * s :=
          mul_le_mul_of_nonneg_left (le_of_lt hnA) hpos
        have h2 : (n : ℝ) / (n + 1 : ℝ) * s = s - 1 / (n + 1 : ℝ) * s := by
          have : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [this]; ring
        have h3 : -(1 / (n + 1 : ℝ) * s) < (r' - s) / 2 := by linarith [(abs_lt.mp hnm).1]
        exact_mod_cast (by linarith : 1 / (n + 1 : ℝ) * h ω + (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) ≤ r')
      exact lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) hev_lt) (by exact_mod_cast hr'r)
  · refine le_of_forall_lt fun a ha => ?_
    induction a using EReal.rec with
    | top => exact absurd ha (not_lt_of_ge le_top)
    | bot =>
      -- Pick any real r below limsup(T ω)
      obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) < limsup (fun n => ((birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) atTop := by
        cases hL : limsup (fun n => ((birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) atTop with
        | bot => simp [hL] at ha
        | top => exact ⟨0, EReal.coe_lt_top 0⟩
        | coe L => exact ⟨L - 1, by exact_mod_cast (by linarith : L - 1 < L)⟩
      -- Reuse the finite-r case by contradiction if limsup = ⊥
      by_contra hle; push Not at hle
      have hbot : limsup (fun (n : ℕ) => ((1 / (n + 1 : ℝ) * h ω + (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) atTop = ⊥ :=
        le_antisymm hle bot_le
      have hfreq : ∃ᶠ n : ℕ in atTop, r < birkhoffAverage ℝ T h n (T ω) := by
        have := frequently_lt_of_lt_limsup (by isBoundedDefault) hr
        exact this.mono fun n hn => by exact_mod_cast hn
      have hev_c : ∀ᶠ n : ℕ in atTop, -(1 / 2 : ℝ) < 1 / (n + 1 : ℝ) * h ω := by
        have h0 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) * h ω) atTop (𝓝 0) := by
          simpa [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (h ω)
        exact h0.eventually (Ioi_mem_nhds (by norm_num))
      have hev_m : ∀ᶠ n : ℕ in atTop, |(1 / (n + 1 : ℝ)) * r| < 1 / 2 := by
        have h0 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) * r) atTop (𝓝 0) := by
          simpa [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const r
        have := h0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
        simpa [Real.dist_eq] using this
      have hfreq_r : ∃ᶠ n : ℕ in atTop, ((r - 1 : ℝ) : EReal) ≤
          ((1 / (n + 1 : ℝ) * h ω + (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal) :=
        (hfreq.and_eventually (hev_c.and hev_m)).mono fun n ⟨hnA, hnc, hnm⟩ => by
          have hpos : (0 : ℝ) ≤ (n : ℝ) / (n + 1 : ℝ) := by positivity
          have h1 : (n : ℝ) / (n + 1 : ℝ) * r ≤ (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) :=
            mul_le_mul_of_nonneg_left (le_of_lt hnA) hpos
          have h2 : (n : ℝ) / (n + 1 : ℝ) * r = r - 1 / (n + 1 : ℝ) * r := by
            have : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [this]; ring
          have h3 : 1 / (n + 1 : ℝ) * r < 1 / 2 := (abs_lt.mp hnm).2
          exact_mod_cast (by linarith : r - 1 ≤ 1 / (n + 1 : ℝ) * h ω + (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω))
      have hge := le_limsup_of_frequently_le hfreq_r (by isBoundedDefault)
      rw [hbot] at hge
      exact not_lt_of_ge hge (EReal.bot_lt_coe _)
    | coe r =>
      obtain ⟨s, hrs, hs_lt⟩ : ∃ s : ℝ, r < s ∧ (s : EReal) < limsup (fun n => ((birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) atTop := by
        cases hL : limsup (fun n => ((birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal)) atTop with
        | bot => simp [hL] at ha
        | top => exact ⟨r + 1, by linarith, EReal.coe_lt_top _⟩
        | coe L =>
          have hrL : r < L := by exact_mod_cast (hL ▸ ha)
          exact ⟨(r + L) / 2, by linarith, by exact_mod_cast (by linarith : (r + L) / 2 < L)⟩
      let r' : ℝ := (r + s) / 2
      have hrr' : r < r' := by dsimp [r']; linarith
      have hr's : r' < s := by dsimp [r']; linarith
      have hfreq : ∃ᶠ n : ℕ in atTop, s < birkhoffAverage ℝ T h n (T ω) := by
        have := frequently_lt_of_lt_limsup (by isBoundedDefault) hs_lt
        exact this.mono fun n hn => by exact_mod_cast hn
      have hev_c : ∀ᶠ n : ℕ in atTop, -((s - r') / 2) < 1 / (n + 1 : ℝ) * h ω := by
        have h0 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) * h ω) atTop (𝓝 0) := by
          simpa [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (h ω)
        exact h0.eventually (Ioi_mem_nhds (by linarith))
      have hev_m : ∀ᶠ n : ℕ in atTop, |(1 / (n + 1 : ℝ)) * s| < (s - r') / 2 := by
        have h0 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) * s) atTop (𝓝 0) := by
          simpa [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const s
        have := h0.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < (s - r') / 2))
        simpa [Real.dist_eq] using this
      have hfreq_r : ∃ᶠ n : ℕ in atTop, (r' : EReal) ≤
          ((1 / (n + 1 : ℝ) * h ω + (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) : ℝ) : EReal) :=
        (hfreq.and_eventually (hev_c.and hev_m)).mono fun n ⟨hnA, hnc, hnm⟩ => by
          have hpos : (0 : ℝ) ≤ (n : ℝ) / (n + 1 : ℝ) := by positivity
          have h1 : (n : ℝ) / (n + 1 : ℝ) * s ≤ (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω) :=
            mul_le_mul_of_nonneg_left (le_of_lt hnA) hpos
          have h2 : (n : ℝ) / (n + 1 : ℝ) * s = s - 1 / (n + 1 : ℝ) * s := by
            have : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [this]; ring
          have h3 : 1 / (n + 1 : ℝ) * s < (s - r') / 2 := (abs_lt.mp hnm).2
          exact_mod_cast (by linarith : r' ≤ 1 / (n + 1 : ℝ) * h ω + (n : ℝ) / (n + 1 : ℝ) * birkhoffAverage ℝ T h n (T ω))
      exact lt_of_lt_of_le (by exact_mod_cast hrr') (le_limsup_of_frequently_le hfreq_r (by isBoundedDefault))

/-- Consequence of the maximal ergodic theorem (`setIntegral_birkhoffSumSup_nonneg`):
for an ergodic measure-preserving map `T` and `h ∈ L¹`, `limsup A_n(h) ≤ ∫ h` a.e. -/
theorem ergodic_limsup_birkhoffAverage_le_zero {T : Ω → Ω} (hT : Ergodic T μ)
    {h : Ω → ℝ} (hh_meas : Measurable h) (hh : Integrable h μ) (hint : ∫ ω, h ω ∂μ < 0) :
    ∀ᵐ ω ∂μ, limsup (fun n => ((birkhoffAverage ℝ T h n ω : ℝ) : EReal)) atTop ≤ 0 := by
  let G : Set Ω := {ω | 0 < limsup (fun n => ((birkhoffAverage ℝ T h n ω : ℝ) : EReal)) atTop}
  have hG_inv : T ⁻¹' G = G := by
    ext ω
    simp only [mem_preimage, G, mem_ofPred_eq, ← limsup_birkhoffAverage_invariant]
  have hG_meas : MeasurableSet G := by
    have havg_meas : ∀ n : ℕ, Measurable (fun ω => ((birkhoffAverage ℝ T h n ω : ℝ) : EReal)) := by
      intro n
      refine measurable_coe_real_ereal.comp ?_
      unfold birkhoffAverage birkhoffSum
      refine (Finset.measurable_sum (Finset.range n) (f := fun k ω => h (T^[k] ω)) fun k _ => ?_).const_smul (n : ℝ)⁻¹
      exact hh_meas.comp (hT.measurable.iterate k)
    have hlim_meas : Measurable (fun ω => limsup (fun n => ((birkhoffAverage ℝ T h n ω : ℝ) : EReal)) atTop) := by
      have heq : (fun ω => limsup (fun n => ((birkhoffAverage ℝ T h n ω : ℝ) : EReal)) atTop) =
          (fun ω => ⨅ n : ℕ, ⨆ m : ℕ, ⨆ (_ : n ≤ m), ((birkhoffAverage ℝ T h m ω : ℝ) : EReal)) := by
        funext ω
        exact limsup_eq_iInf_iSup_of_nat
      rw [heq]
      exact Measurable.iInf fun n => Measurable.iSup fun m => Measurable.iSup fun _ => havg_meas m
    exact hlim_meas measurableSet_Ioi
  have hG_zero : μ G = 0 := by
    have hG_ae_inv : T ⁻¹' G =ᵐ[μ] G := by rw [hG_inv]
    rcases hT.ae_empty_or_univ hG_meas.nullMeasurableSet hG_ae_inv with h0 | huniv
    · exact ae_eq_empty.mp h0
    · exfalso
      -- On G = univ a.e., birkhoffSumSup T h > 0 a.e., contradicting setIntegral_birkhoffSumSup_nonneg
      have hsub : G ⊆ {ω | 0 < birkhoffSumSup T h ω} := by
        intro ω hω
        have hfreq : ∃ᶠ n : ℕ in atTop, (0 : EReal) < ((birkhoffAverage ℝ T h n ω : ℝ) : EReal) :=
          frequently_lt_of_lt_limsup (by isBoundedDefault) hω
        obtain ⟨n, hn⟩ := hfreq.exists
        have hpos : (0 : ℝ) < birkhoffAverage ℝ T h n ω := by exact_mod_cast hn
        have hsum_pos : 0 < birkhoffSum T h n ω := by
          unfold birkhoffAverage at hpos
          by_cases hn0 : n = 0
          · simp [hn0] at hpos
          · have hinv : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
            rw [smul_eq_mul] at hpos
            nlinarith
        exact lt_of_lt_of_le (by exact_mod_cast hsum_pos)
          (le_iSup (fun k => ((birkhoffSum T h k ω : ℝ) : EReal)) n)
      have hae_sup : ∀ᵐ ω ∂μ, ω ∈ {ω | 0 < birkhoffSumSup T h ω} := by
        filter_upwards [huniv] with ω hω
        exact hsub (hω.mpr trivial)
      have hnn := setIntegral_birkhoffSumSup_nonneg μ hT.toMeasurePreserving hh
      have hset_eq : ∫ ω in {ω | 0 < birkhoffSumSup T h ω}, h ω ∂μ = ∫ ω, h ω ∂μ := by
        have h1 : ∫ ω in {ω | 0 < birkhoffSumSup T h ω}, h ω ∂μ = ∫ ω in univ, h ω ∂μ :=
          setIntegral_congr_set (by filter_upwards [hae_sup] with ω hω; simp [hω])
        simpa [setIntegral_univ] using h1
      linarith
  rw [ae_iff]
  exact measure_mono_null (fun ω hω => by simpa [G] using hω) hG_zero

/-- For an ergodic measure-preserving map `T` and a measurable integrable `g` with `∫ g < 0`,
the Birkhoff sums `birkhoffSum T g n ω` tend to `-∞` almost everywhere. -/
theorem ergodic_birkhoffSum_tendsto_atBot {T : Ω → Ω} (hT : Ergodic T μ)
    {g : Ω → ℝ} (hg_meas : Measurable g) (hg : Integrable g μ) (hint : ∫ ω, g ω ∂μ < 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => birkhoffSum T g n ω) atTop atBot := by
  let δ : ℝ := -(∫ ω, g ω ∂μ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let h : Ω → ℝ := fun ω => g ω + δ
  have hh_int : Integrable h μ := hg.add (integrable_const δ)
  have hh_neg : ∫ ω, h ω ∂μ < 0 := by
    change ∫ ω, (g ω + δ) ∂μ < 0
    rw [integral_add hg (integrable_const δ)]
    simp; dsimp [δ]; linarith
  have hh_meas : Measurable h := hg_meas.add measurable_const
  filter_upwards [ergodic_limsup_birkhoffAverage_le_zero hT hh_meas hh_int hh_neg] with ω hω
  have hlt : limsup (fun n => ((birkhoffAverage ℝ T h n ω : ℝ) : EReal)) atTop < ((δ / 2 : ℝ) : EReal) :=
    lt_of_le_of_lt hω (by exact_mod_cast (by linarith : (0 : ℝ) < δ / 2))
  have hev : ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ T h n ω < δ / 2 := by
    filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
    exact_mod_cast hn
  have hbound : ∀ᶠ n : ℕ in atTop, birkhoffSum T g n ω ≤ -(δ / 2) * (n : ℝ) := by
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have havg : birkhoffAverage ℝ T h n ω = birkhoffAverage ℝ T g n ω + δ := by
      unfold birkhoffAverage
      change (n : ℝ)⁻¹ • birkhoffSum T (g + fun _ => δ) n ω = (n : ℝ)⁻¹ • birkhoffSum T g n ω + δ
      rw [birkhoffSum_add]
      simp only [Pi.add_apply, birkhoffSum_const, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
        Pi.natCast_apply]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hg_lt : birkhoffAverage ℝ T g n ω < -(δ / 2) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold birkhoffAverage at hg_lt
    rw [smul_eq_mul] at hg_lt
    have := mul_lt_mul_of_pos_left hg_lt hn_pos
    field_simp [ne_of_gt hn_pos] at this
    linarith
  have hlin : Tendsto (fun n : ℕ => -(δ / 2) * (n : ℝ)) atTop atBot :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith)
  exact tendsto_atBot_mono' atTop hbound hlin

/-- For an ergodic measure-preserving map `T` and a measurable integrable `g` with `0 < ∫ g`,
the Birkhoff sums `birkhoffSum T g n ω` tend to `+∞` almost everywhere. -/
theorem ergodic_birkhoffSum_tendsto_atTop {T : Ω → Ω} (hT : Ergodic T μ)
    {g : Ω → ℝ} (hg_meas : Measurable g) (hg : Integrable g μ) (hint : 0 < ∫ ω, g ω ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => birkhoffSum T g n ω) atTop atTop := by
  have hneg_int : ∫ ω, (-g ω) ∂μ < 0 := by rw [integral_neg]; linarith
  filter_upwards [ergodic_birkhoffSum_tendsto_atBot hT hg_meas.neg hg.neg hneg_int] with ω hω
  have : (fun n => birkhoffSum T (-g) n ω) = (fun n => -birkhoffSum T g n ω) := by
    funext n
    exact congr_fun (congr_fun (birkhoffSum_neg T g) n) ω
  rw [this] at hω
  exact tendsto_neg_atBot_iff.mp hω

end Ergodic

/-! ## Step 3b: Backward limit `uStar`, stationary recursion, transience (ii), Jensen (iii) -/

section Theorem1Discrete

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def uBack (a c : ℝ) (hc : 0 < c) (T : Ω ≃ᵐ Ω) (b₀ E₀ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => c
  | n + 1, ω => phi a c hc (b₀ (T.symm ω)) (uBack a c hc T b₀ E₀ n (T.symm ω)) (E₀ (T.symm ω))

def uFwd (a c : ℝ) (hc : 0 < c) (T : Ω ≃ᵐ Ω) (b₀ E₀ : Ω → ℝ) : ℕ → Ω → ℝ → ℝ
  | 0, _, u₀ => u₀
  | n + 1, ω, u₀ => phi a c hc (b₀ (T^[n] ω)) (uFwd a c hc T b₀ E₀ n ω u₀) (E₀ (T^[n] ω))

lemma uBack_ge_c {a c : ℝ} (hc : 0 < c) (T : Ω ≃ᵐ Ω) (b₀ E₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    c ≤ uBack a c hc T b₀ E₀ n ω := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    unfold uBack phi
    linarith [flow_ge_c (a := a) hc (b₀ (T.symm ω)) (uBack a c hc T b₀ E₀ n (T.symm ω)) (E₀ (T.symm ω))]

lemma uFwd_ge_c {a c : ℝ} (hc : 0 < c) (T : Ω ≃ᵐ Ω) (b₀ E₀ : Ω → ℝ) (n : ℕ) (ω : Ω)
    {u₀ : ℝ} (hu₀ : c ≤ u₀) : c ≤ uFwd a c hc T b₀ E₀ n ω u₀ := by
  cases n with
  | zero => exact hu₀
  | succ n =>
    unfold uFwd phi
    linarith [flow_ge_c (a := a) hc (b₀ (T^[n] ω)) (uFwd a c hc T b₀ E₀ n ω u₀) (E₀ (T^[n] ω))]

lemma uBack_succ_apply_T {a c : ℝ} (hc : 0 < c) (T : Ω ≃ᵐ Ω) (b₀ E₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    uBack a c hc T b₀ E₀ (n + 1) (T ω) =
      phi a c hc (b₀ ω) (uBack a c hc T b₀ E₀ n ω) (E₀ ω) := by
  simp [uBack]

lemma uBack_mono {a c : ℝ} (hc : 0 < c) (T : Ω ≃ᵐ Ω) (b₀ E₀ : Ω → ℝ) (ω : Ω) :
    Monotone (fun n => uBack a c hc T b₀ E₀ n ω) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing ω with
  | zero =>
    simp only [uBack, phi_at_c]
    linarith
  | succ n ih =>
    simp only [uBack]
    exact (phi_strictMonoOn hc (b₀ (T.symm ω)) (E₀ (T.symm ω))).monotoneOn
      (uBack_ge_c hc T b₀ E₀ n (T.symm ω))
      (uBack_ge_c hc T b₀ E₀ (n + 1) (T.symm ω))
      (ih (T.symm ω))

lemma uBack_le_sup_birkhoff {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (T : Ω ≃ᵐ Ω) {b₀ E₀ : Ω → ℝ} (hb : ∀ ω, 0 < b₀ ω) (hE : ∀ ω, 0 ≤ E₀ ω)
    {K : ℝ} (hK : c < K) (n : ℕ) (ω : Ω) :
    let ξ' : Ω → ℝ := fun w => 1 - (1 - c / K) * a * E₀ (T.symm w) / b₀ (T.symm w)
    uBack a c hc T b₀ E₀ n ω ≤
      K + 1 + ((Finset.range (n + 1)).sup' (by simp)
        (fun k => birkhoffSum T.symm ξ' k ω)) := by
  intro ξ'
  induction n generalizing ω with
  | zero =>
    have h0 : (0 : ℝ) ≤ (Finset.range 1).sup' (by simp) (fun k => birkhoffSum T.symm ξ' k ω) := by
      have := Finset.le_sup' (f := fun k => birkhoffSum T.symm ξ' k ω) (show 0 ∈ Finset.range 1 by simp)
      simpa [birkhoffSum_zero] using this
    change c ≤ K + 1 + (Finset.range 1).sup' (by simp) (fun k => birkhoffSum T.symm ξ' k ω)
    linarith
  | succ n ih =>
    have hupper := phi_upper_bound ha hc (hb (T.symm ω)) hK (hE (T.symm ω))
      (u := uBack a c hc T b₀ E₀ n (T.symm ω))
    have hle_max : uBack a c hc T b₀ E₀ (n + 1) ω ≤
        max (K + 1) (uBack a c hc T b₀ E₀ n (T.symm ω) + ξ' ω) := by
      dsimp only [uBack, ξ']
      have hrew : uBack a c hc T b₀ E₀ n (T.symm ω) + 1 -
          (1 - c / K) * a * E₀ (T.symm ω) / b₀ (T.symm ω) =
          uBack a c hc T b₀ E₀ n (T.symm ω) +
          (1 - (1 - c / K) * a * E₀ (T.symm ω) / b₀ (T.symm ω)) := by ring
      rw [hrew] at hupper
      exact hupper
    refine hle_max.trans (max_le ?_ ?_)
    · have h0 : (0 : ℝ) ≤ (Finset.range (n + 2)).sup' (by simp)
          (fun k => birkhoffSum T.symm ξ' k ω) := by
        have h := Finset.le_sup' (f := fun k => birkhoffSum T.symm ξ' k ω)
          (show 0 ∈ Finset.range (n + 2) by simp)
        rw [birkhoffSum_zero, Pi.zero_apply] at h
        exact h
      linarith
    · have hih := ih (T.symm ω)
      have hsup_le :
          (Finset.range (n + 1)).sup' (by simp)
            (fun k => birkhoffSum T.symm ξ' k (T.symm ω)) + ξ' ω ≤
          (Finset.range (n + 2)).sup' (by simp)
            (fun k => birkhoffSum T.symm ξ' k ω) := by
        obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' (by simp : (Finset.range (n + 1)).Nonempty)
          (fun k => birkhoffSum T.symm ξ' k (T.symm ω))
        rw [hkeq]
        have hstep : birkhoffSum T.symm ξ' k (T.symm ω) + ξ' ω =
            birkhoffSum T.symm ξ' (k + 1) ω := by
          unfold birkhoffSum
          rw [Finset.sum_range_succ']
          simp [Function.iterate_succ_apply, add_comm]
        rw [hstep]
        exact Finset.le_sup' (f := fun j => birkhoffSum T.symm ξ' j ω)
          (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      linarith

/-- Measurable-equiv version of ergodicity of `T.symm`. -/
lemma ergodic_symm {T : Ω ≃ᵐ Ω} (hT : Ergodic T μ) : Ergodic T.symm μ := by
  refine ⟨hT.toMeasurePreserving.symm T, ?_⟩
  refine ⟨fun s hs hinv => ?_⟩
  have hinv_T : T ⁻¹' s =ᵐ[μ] s := by
    have h1 := hT.toMeasurePreserving.quasiMeasurePreserving.preimage_ae_eq hinv
    have hcomp : T ⁻¹' (T.symm ⁻¹' s) = s := by
      ext ω; simp
    rw [hcomp] at h1
    exact h1.symm
  exact hT.aeconst_set hs hinv_T

/-- Forward iteration lower bound from (C). -/
lemma uFwd_ge_add_birkhoff {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (T : Ω ≃ᵐ Ω) {b₀ E₀ : Ω → ℝ} (hb : ∀ ω, 0 < b₀ ω) (hE : ∀ ω, 0 ≤ E₀ ω)
    (n : ℕ) (ω : Ω) (u₀ : ℝ) :
    u₀ + birkhoffSum T (fun w => 1 - a * E₀ w / b₀ w) n ω ≤ uFwd a c hc T b₀ E₀ n ω u₀ := by
  induction n with
  | zero => simp [uFwd, birkhoffSum_zero]
  | succ n ih =>
    have hlow := phi_lower_bound ha hc (hb (T^[n] ω)) (hE (T^[n] ω))
      (u := uFwd a c hc T b₀ E₀ n ω u₀)
    have hsum : birkhoffSum T (fun w => 1 - a * E₀ w / b₀ w) (n + 1) ω =
        birkhoffSum T (fun w => 1 - a * E₀ w / b₀ w) n ω +
          (1 - a * E₀ (T^[n] ω) / b₀ (T^[n] ω)) := by
      unfold birkhoffSum
      rw [Finset.sum_range_succ]
    simp only [uFwd]
    linarith

/-- Theorem 1(i) (discrete / Palm-time core): when `a * ∫ (1/b₀) > 1`, the backward
limit `uStar ω := ⨆ n, uBack n ω` is finite a.s., lies in `[c, ∞)`, and solves the
stationary recursion `uStar (T ω) = phi a c hc (b₀ ω) (uStar ω) (E₀ ω)` a.e. -/
theorem theorem1_part_i_stationary {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (T : Ω ≃ᵐ Ω) (hT : Ergodic T μ)
    {b₀ E₀ : Ω → ℝ}
    (hb_meas : Measurable b₀) (hE_meas : Measurable E₀)
    (hb_pos : ∀ ω, 0 < b₀ ω) (hE_nn : ∀ ω, 0 ≤ E₀ ω)
    (hxi_int : ∀ θ : ℝ, Integrable (fun ω => 1 - θ * a * E₀ ω / b₀ ω) μ)
    (hE_mean : ∀ θ : ℝ, ∫ ω, (1 - θ * a * E₀ ω / b₀ ω) ∂μ = 1 - θ * a * (∫ ω, 1 / b₀ ω ∂μ))
    (hsuper : 1 < a * ∫ ω, 1 / b₀ ω ∂μ) :
    let uStar : Ω → ℝ := fun ω => ⨆ n : ℕ, uBack a c hc T b₀ E₀ n ω
    (∀ᵐ ω ∂μ, BddAbove (range fun n => uBack a c hc T b₀ E₀ n ω)) ∧
    (∀ᵐ ω ∂μ, c ≤ uStar ω) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => uBack a c hc T b₀ E₀ n ω) atTop (𝓝 (uStar ω))) ∧
    (∀ᵐ ω ∂μ, uStar (T ω) = phi a c hc (b₀ ω) (uStar ω) (E₀ ω)) := by
  intro uStar
  -- Choose K > c so large that (1 - c/K) * a * m > 1
  set m : ℝ := ∫ ω, 1 / b₀ ω ∂μ
  have hε : 0 < 1 - 1 / (a * m) := by
    have : 1 / (a * m) < 1 := (div_lt_one (by linarith)).mpr hsuper
    linarith
  let K : ℝ := c / (1 - 1 / (a * m)) + 1
  have hK_gt_c : c < K := by
    dsimp [K]
    have hle1 : 1 - 1 / (a * m) < 1 := by
      have : 0 < 1 / (a * m) := div_pos one_pos (by linarith)
      linarith
    have hgt : c < c / (1 - 1 / (a * m)) := (lt_div_iff₀ hε).mpr (by nlinarith)
    linarith
  let θ : ℝ := 1 - c / K
  have hθ_am : 1 < θ * a * m := by
    have hK_pos : 0 < K := lt_trans hc hK_gt_c
    have h1 : c / K < 1 - 1 / (a * m) := by
      rw [div_lt_iff₀ hK_pos]
      have h2 : c = (c / (1 - 1 / (a * m))) * (1 - 1 / (a * m)) :=
        (div_mul_cancel₀ c (ne_of_gt hε)).symm
      dsimp [K]
      nlinarith
    have h3 : 1 / (a * m) < θ := by dsimp [θ]; linarith
    have ham_pos : 0 < a * m := by linarith
    have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hsuper; linarith
    have := mul_lt_mul_of_pos_right h3 ham_pos
    rw [div_mul_cancel₀ _ (ne_of_gt ham_pos)] at this
    linarith
  let ξ : Ω → ℝ := fun w => 1 - θ * a * E₀ w / b₀ w
  let ξ' : Ω → ℝ := fun w => ξ (T.symm w)
  have hT_symm : Ergodic T.symm μ := ergodic_symm hT
  have hξ_meas : Measurable ξ :=
    measurable_const.sub (((hE_meas.const_mul (θ * a)).div hb_meas))
  have hξ'_meas : Measurable ξ' := hξ_meas.comp T.symm.measurable
  have hξ'_int : Integrable ξ' μ :=
    (hT_symm.toMeasurePreserving.integrable_comp_of_integrable (hxi_int θ))
  have hξ'_neg : ∫ ω, ξ' ω ∂μ < 0 := by
    have heq : ∫ ω, ξ' ω ∂μ = ∫ ω, ξ ω ∂μ :=
      hT_symm.toMeasurePreserving.integral_comp' ξ
    rw [heq, hE_mean θ]
    linarith
  have hbot := ergodic_birkhoffSum_tendsto_atBot hT_symm hξ'_meas hξ'_int hξ'_neg
  have hbdd : ∀ᵐ ω ∂μ, BddAbove (range fun n => uBack a c hc T b₀ E₀ n ω) := by
    filter_upwards [hbot] with ω hω
    -- Since birkhoffSum → -∞, it is bounded above by some B
    have hev : ∀ᶠ k : ℕ in atTop, birkhoffSum T.symm ξ' k ω ≤ 0 :=
      hω.eventually (eventually_le_atBot 0)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let B : ℝ := max 0 ((Finset.range (N + 1)).sup' (by simp)
      (fun k => birkhoffSum T.symm ξ' k ω))
    have hall : ∀ k : ℕ, birkhoffSum T.symm ξ' k ω ≤ B := by
      intro k
      by_cases hk : k ≤ N
      · exact le_trans (Finset.le_sup' (f := fun k => birkhoffSum T.symm ξ' k ω)
          (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
      · exact le_trans (hN k (by omega)) (le_max_left _ _)
    refine ⟨K + 1 + B, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle := uBack_le_sup_birkhoff ha hc T hb_pos hE_nn hK_gt_c n ω
    have hsup_le : (Finset.range (n + 1)).sup' (by simp)
        (fun k => birkhoffSum T.symm ξ' k ω) ≤ B :=
      Finset.sup'_le _ _ fun k _ => hall k
    linarith
  have hge : ∀ᵐ ω ∂μ, c ≤ uStar ω := by
    filter_upwards [hbdd] with ω hω
    exact le_ciSup_of_le hω 0 (uBack_ge_c hc T b₀ E₀ 0 ω)
  have htend : ∀ᵐ ω ∂μ, Tendsto (fun n => uBack a c hc T b₀ E₀ n ω) atTop (𝓝 (uStar ω)) := by
    filter_upwards [hbdd] with ω hω
    exact tendsto_atTop_ciSup (uBack_mono hc T b₀ E₀ ω) hω
  have hbdd_T : ∀ᵐ ω ∂μ, BddAbove (range fun n => uBack a c hc T b₀ E₀ n (T ω)) :=
    hT.toMeasurePreserving.quasiMeasurePreserving.ae hbdd
  have hrec : ∀ᵐ ω ∂μ, uStar (T ω) = phi a c hc (b₀ ω) (uStar ω) (E₀ ω) := by
    filter_upwards [hbdd, hge, htend, hbdd_T] with ω hω_bdd hω_ge hω_tend hTω_bdd
    have hL : Tendsto (fun n => uBack a c hc T b₀ E₀ (n + 1) (T ω)) atTop (𝓝 (uStar (T ω))) :=
      (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_atTop_ciSup (uBack_mono hc T b₀ E₀ (T ω)) hTω_bdd)
    have hR : Tendsto (fun n => phi a c hc (b₀ ω) (uBack a c hc T b₀ E₀ n ω) (E₀ ω)) atTop
        (𝓝 (phi a c hc (b₀ ω) (uStar ω) (E₀ ω))) := by
      have hcw := (phi_continuousOn (a := a) hc (b₀ ω) (E₀ ω)) (uStar ω) hω_ge
      refine hcw.tendsto.comp ?_
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hω_tend
        (Eventually.of_forall fun n => uBack_ge_c hc T b₀ E₀ n ω)
    have heq_seq : (fun n => uBack a c hc T b₀ E₀ (n + 1) (T ω)) =
        (fun n => phi a c hc (b₀ ω) (uBack a c hc T b₀ E₀ n ω) (E₀ ω)) := by
      funext n; exact uBack_succ_apply_T hc T b₀ E₀ n ω
    rw [heq_seq] at hL
    exact tendsto_nhds_unique hL hR
  exact ⟨hbdd, hge, htend, hrec⟩

/-- Theorem 1(ii): when `a * ∫ (1/b₀) < 1`, from every starting value `u₀`,
`uFwd n ω u₀ → +∞` almost surely, and no finite measurable stationary solution exists. -/
theorem theorem1_part_ii_transient {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (T : Ω ≃ᵐ Ω) (hT : Ergodic T μ)
    {b₀ E₀ : Ω → ℝ}
    (hb_meas : Measurable b₀) (hE_meas : Measurable E₀)
    (hb_pos : ∀ ω, 0 < b₀ ω) (hE_nn : ∀ ω, 0 ≤ E₀ ω)
    (hξ_int : Integrable (fun ω => 1 - a * E₀ ω / b₀ ω) μ)
    (hξ_mean : ∫ ω, (1 - a * E₀ ω / b₀ ω) ∂μ = 1 - a * (∫ ω, 1 / b₀ ω ∂μ))
    (hsub : a * ∫ ω, 1 / b₀ ω ∂μ < 1) :
    (∀ u₀ : ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => uFwd a c hc T b₀ E₀ n ω u₀) atTop atTop) ∧
    (¬ ∃ v : Ω → ℝ, Measurable v ∧
      (∀ᵐ ω ∂μ, v (T ω) = phi a c hc (b₀ ω) (v ω) (E₀ ω))) := by
  let ξ : Ω → ℝ := fun w => 1 - a * E₀ w / b₀ w
  have hξ_meas : Measurable ξ :=
    measurable_const.sub ((hE_meas.const_mul a).div hb_meas)
  have hξ_pos : 0 < ∫ ω, ξ ω ∂μ := by rw [hξ_mean]; linarith
  have htop := ergodic_birkhoffSum_tendsto_atTop hT hξ_meas hξ_int hξ_pos
  have hdiv : ∀ u₀ : ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => uFwd a c hc T b₀ E₀ n ω u₀) atTop atTop := by
    intro u₀
    filter_upwards [htop] with ω hω
    have hlow : ∀ n : ℕ, u₀ + birkhoffSum T ξ n ω ≤ uFwd a c hc T b₀ E₀ n ω u₀ :=
      fun n => uFwd_ge_add_birkhoff ha hc T hb_pos hE_nn n ω u₀
    exact tendsto_atTop_mono hlow (tendsto_atTop_add_const_left atTop u₀ hω)
  refine ⟨hdiv, ?_⟩
  rintro ⟨v, hv_meas, hv_rec⟩
  -- For every n, v (T^[n] ω) = uFwd n ω (v ω) a.e.
  have hv_iter : ∀ n : ℕ, ∀ᵐ ω ∂μ, v (T^[n] ω) = uFwd a c hc T b₀ E₀ n ω (v ω) := by
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      have hrec_n : ∀ᵐ ω ∂μ, v (T (T^[n] ω)) =
          phi a c hc (b₀ (T^[n] ω)) (v (T^[n] ω)) (E₀ (T^[n] ω)) :=
        (hT.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae hv_rec
      filter_upwards [ih, hrec_n] with ω hω1 hω2
      rw [Function.iterate_succ_apply', hω2, hω1]
      rfl
  have hv_top : ∀ᵐ ω ∂μ, Tendsto (fun n => v (T^[n] ω)) atTop atTop := by
    filter_upwards [ae_all_iff.mpr hv_iter, htop] with ω hω_it hω_top
    have hlow : ∀ n : ℕ, v ω + birkhoffSum T ξ n ω ≤ v (T^[n] ω) := fun n => by
      rw [hω_it n]
      exact uFwd_ge_add_birkhoff ha hc T hb_pos hE_nn n ω (v ω)
    exact tendsto_atTop_mono hlow (tendsto_atTop_add_const_left atTop (v ω) hω_top)
  -- For every M : ℕ, μ {v ≤ M} = μ {v ∘ T^[n] ≤ M} → 0
  have hzero : ∀ M : ℕ, μ {ω | v ω ≤ (M : ℝ)} = 0 := by
    intro M
    have heq_n : ∀ n : ℕ, μ {ω | v ω ≤ (M : ℝ)} = μ {ω | v (T^[n] ω) ≤ (M : ℝ)} := fun n =>
      ((hT.toMeasurePreserving.iterate n).measure_preimage
        (hv_meas measurableSet_Iic).nullMeasurableSet).symm
    have hlim_ind : ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ => ({ω' | v (T^[n] ω') ≤ (M : ℝ)} : Set Ω).indicator (fun _ => (1 : ℝ)) ω)
          atTop (𝓝 0) := by
      filter_upwards [hv_top] with ω hω
      have hev : ∀ᶠ n : ℕ in atTop, (M : ℝ) < v (T^[n] ω) :=
        hω.eventually (eventually_gt_atTop (M : ℝ))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp [Set.indicator_of_notMem (show ω ∉ {ω' | v (T^[n] ω') ≤ (M : ℝ)} by
        simp; linarith)]
    have hdom : Tendsto (fun n : ℕ => ∫ ω,
        ({ω' | v (T^[n] ω') ≤ (M : ℝ)} : Set Ω).indicator (fun _ => (1 : ℝ)) ω ∂μ)
        atTop (𝓝 0) := by
      have hbd : ∀ n : ℕ, ∀ᵐ ω ∂μ,
          ‖({ω' | v (T^[n] ω') ≤ (M : ℝ)} : Set Ω).indicator (fun _ => (1 : ℝ)) ω‖ ≤ 1 := by
        intro n
        refine ae_of_all _ fun ω => ?_
        by_cases h : ω ∈ {ω' | v (T^[n] ω') ≤ (M : ℝ)}
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h]
      have hmeas_ind : ∀ n : ℕ,
          AEStronglyMeasurable
            (({ω' | v (T^[n] ω') ≤ (M : ℝ)} : Set Ω).indicator (fun _ => (1 : ℝ))) μ :=
        fun n => aestronglyMeasurable_const.indicator
          ((hv_meas.comp (hT.measurable.iterate n)) measurableSet_Iic)
      simpa using tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
        hmeas_ind (integrable_const (1 : ℝ)) hbd hlim_ind
    have hreal_zero : μ.real {ω | v ω ≤ (M : ℝ)} = 0 := by
      refine tendsto_nhds_unique (l := atTop) (f := fun _ : ℕ => μ.real {ω | v ω ≤ (M : ℝ)})
        tendsto_const_nhds ?_
      refine hdom.congr fun n => ?_
      have hms : MeasurableSet ({ω' | v (T^[n] ω') ≤ (M : ℝ)} : Set Ω) :=
        (hv_meas.comp (hT.measurable.iterate n)) measurableSet_Iic
      rw [integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, ← heq_n n, Measure.real]
    exact (ENNReal.toReal_eq_zero_iff (μ {ω | v ω ≤ (M : ℝ)})).mp hreal_zero |>.resolve_right
      (measure_ne_top μ _)
  have huniv_zero : μ univ = 0 := by
    have hcov : (univ : Set Ω) ⊆ ⋃ M : ℕ, {ω | v ω ≤ (M : ℝ)} := by
      intro ω _
      obtain ⟨M, hM⟩ := exists_nat_ge (v ω)
      exact mem_iUnion.mpr ⟨M, hM⟩
    exact measure_mono_null hcov (measure_iUnion_null hzero)
  simp [measure_univ] at huniv_zero

/-- Theorem 1(iii): by Jensen's inequality for the convex function `y ↦ y⁻¹` on `(0, ∞)`,
`1 / E[b₀] ≤ E[1 / b₀]`. Thus `a > E[b₀]` implies `a * E[1 / b₀] > 1`. -/
theorem theorem1_part_iii_jensen {b₀ : Ω → ℝ}
    (hb_pos : ∀ ω, 0 < b₀ ω) (hb_int : Integrable b₀ μ) (hinv_int : Integrable (fun ω => (b₀ ω)⁻¹) μ) :
    (∫ ω, b₀ ω ∂μ)⁻¹ ≤ ∫ ω, (b₀ ω)⁻¹ ∂μ := by
  set m : ℝ := ∫ ω, b₀ ω ∂μ
  have hm_pos : 0 < m := by
    have hnn : 0 ≤ m := integral_nonneg fun ω => le_of_lt (hb_pos ω)
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hae : ∀ᵐ ω ∂μ, b₀ ω = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => le_of_lt (hb_pos ω)) hb_int).mp h0.symm
      have hfalse : ∀ᵐ _ : Ω ∂μ, False := by
        filter_upwards [hae] with ω hω
        exact ne_of_gt (hb_pos ω) hω
      have h0u : μ univ = 0 := by simpa [ae_iff] using hfalse
      simp [measure_univ] at h0u
    · exact hpos
  have hpoint : ∀ ω, (b₀ ω)⁻¹ - m⁻¹ + m⁻¹ ^ 2 * (b₀ ω - m) = (b₀ ω - m) ^ 2 / (m ^ 2 * b₀ ω) := by
    intro ω
    have hb : b₀ ω ≠ 0 := ne_of_gt (hb_pos ω)
    have hm : m ≠ 0 := ne_of_gt hm_pos
    field_simp [hb, hm]; ring
  have hnn : ∀ ω, 0 ≤ (b₀ ω)⁻¹ - m⁻¹ + m⁻¹ ^ 2 * (b₀ ω - m) := fun ω => by
    rw [hpoint]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (le_of_lt (hb_pos ω)))
  have hI1 : Integrable (fun ω => (b₀ ω)⁻¹ - m⁻¹) μ := hinv_int.sub (integrable_const _)
  have hI2 : Integrable (fun ω => m⁻¹ ^ 2 * (b₀ ω - m)) μ :=
    (hb_int.sub (integrable_const _)).const_mul _
  have hint_nn : 0 ≤ ∫ ω, ((b₀ ω)⁻¹ - m⁻¹ + m⁻¹ ^ 2 * (b₀ ω - m)) ∂μ := integral_nonneg hnn
  rw [integral_add hI1 hI2,
    integral_sub hinv_int (integrable_const _),
    integral_const_mul,
    integral_sub hb_int (integrable_const _)] at hint_nn
  simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    at hint_nn
  linarith

end Theorem1Discrete

/-! ## Step 3c: Convergence from every starting value `u₀ ≥ c` and inter-arrival time `τ` -/

/-- Exact exponential contraction of `|flow u' - flow u|` over one step when
`c ≤ u < u'`, `0 < b ≤ B`, and `E ≥ 1`. -/
lemma flow_diff_le_mul_exp {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {b B M D u u' E : ℝ}
    (hb : 0 < b) (hbB : b ≤ B) (hM : c ≤ M) (hD : 0 ≤ D)
    (hu : c ≤ u) (huM : u ≤ M) (huu' : u < u') (hdiff : u' - u ≤ D) (hE : 1 ≤ E) :
    flow a c hc b u' E - flow a c hc b u E ≤
      (u' - u) * Real.exp (-(a * c / (B * M * (M + D)))) := by
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  have hM_pos : 0 < M := lt_of_lt_of_le hc hM
  have hMD_pos : 0 < M + D := by linarith
  let κ : ℝ := a * c / (B * M * (M + D))
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  -- Non-expansiveness from H = 1 to H = E gives diff(E) ≤ diff(1)
  have hstep_to_1 : flow a c hc b u' E - flow a c hc b u E ≤
      flow a c hc b u' 1 - flow a c hc b u 1 := by
    rcases eq_or_lt_of_le hE with rfl | hE1
    · exact le_rfl
    · have h1 := (phi_contraction ha hc hb
        (flow_ge_c (a := a) hc b u 1)
        (flow_strictMonoOn (a := a) hc b 1 hu (hu.trans (le_of_lt huu')) huu')
        (sub_pos.mpr hE1)).2
      simp only [phi] at h1
      rw [show flow a c hc b (flow a c hc b u' 1) (E - 1) = flow a c hc b u' E by
            rw [flow_add_time]; ring_nf,
          show flow a c hc b (flow a c hc b u 1) (E - 1) = flow a c hc b u E by
            rw [flow_add_time]; ring_nf] at h1
      linarith
  refine hstep_to_1.trans ?_
  -- For H ∈ [0, 1], g(H) = (flow u' H - flow u H) * exp(κ * H) is nonincreasing
  let d : ℝ → ℝ := fun H => flow a c hc b u' H - flow a c hc b u H
  let gfn : ℝ → ℝ := fun H => d H * Real.exp (κ * H)
  have hd_pos : ∀ H : ℝ, 0 < d H := fun H =>
    sub_pos.mpr (flow_strictMonoOn hc b H hu (hu.trans (le_of_lt huu')) huu')
  -- Bound: flow is nonincreasing in H ≥ 0
  have hflow_anti : ∀ {v H : ℝ}, c ≤ v → 0 ≤ H → flow a c hc b v H ≤ v := by
    intro v H hv hH
    by_cases hvc : v ≤ c
    · rw [flow_eq_c_of_le hc hvc]; linarith
    · unfold flow; rw [ite_eq_right hvc]
      have : psiInv c hc (psi c (v - c) - (a / b) * H) ≤ v - c := by
        have h := (psiInv_strictMono hc).monotone
          (show psi c (v - c) - (a / b) * H ≤ psi c (v - c) by
            have : 0 ≤ (a / b) * H := mul_nonneg (div_nonneg (le_of_lt ha) (le_of_lt hb)) hH
            linarith)
        rwa [psiInv_psi hc (by linarith : 0 < v - c)] at h
      linarith
  -- Case split on u = c vs u > c
  by_cases huc : u ≤ c
  · have hu_eq : u = c := le_antisymm huc hu
    have hu'c : c < u' := lt_of_le_of_lt hu huu'
    have hdu : ∀ H : ℝ, flow a c hc b u H = c := fun H => flow_eq_c_of_le hc huc
    have hderiv_g : ∀ H ∈ Icc (0 : ℝ) 1,
        HasDerivAt gfn
          ((-(a / b) * (1 - c / flow a c hc b u' H) + κ * (flow a c hc b u' H - c)) *
            Real.exp (κ * H)) H := by
      intro H _
      have hdH : HasDerivAt d (-(a / b) * (1 - c / flow a c hc b u' H)) H := by
        have heq : d = fun s => flow a c hc b u' s - c := by funext s; simp [d, hdu]
        rw [heq]
        exact (flow_hasDerivAt hc hu'c H).sub_const c
      have hexp : HasDerivAt (fun s => Real.exp (κ * s)) (κ * Real.exp (κ * H)) H := by
        have h := (Real.hasDerivAt_exp (κ * H)).comp H ((hasDerivAt_id H).const_mul κ)
        exact (by simpa [Function.comp_def, mul_comm] using h :
          HasDerivAt (fun s => Real.exp (κ * s)) (κ * Real.exp (κ * H)) H)
      refine (hdH.mul hexp).congr_deriv ?_
      simp only [d, hdu]; ring
    have hderiv_le : ∀ H ∈ Icc (0 : ℝ) 1,
        (-(a / b) * (1 - c / flow a c hc b u' H) + κ * (flow a c hc b u' H - c)) *
          Real.exp (κ * H) ≤ 0 := by
      intro H hH
      have hfu'_gt : c < flow a c hc b u' H := flow_gt_c hc hu'c
      have hfu'_le : flow a c hc b u' H ≤ M + D :=
        (hflow_anti (le_of_lt hu'c) hH.1).trans (by linarith)
      have hinner : -(a / b) * (1 - c / flow a c hc b u' H) + κ * (flow a c hc b u' H - c) ≤ 0 := by
        have h1 : 1 - c / flow a c hc b u' H = (flow a c hc b u' H - c) / flow a c hc b u' H := by
          field_simp [ne_of_gt (lt_trans hc hfu'_gt)]
        rw [h1]
        have hpos_diff : 0 ≤ flow a c hc b u' H - c := by linarith
        have hcoeff : κ ≤ a / (b * flow a c hc b u' H) := by
          have h1' : a * c / (B * M * (M + D)) ≤ a / (B * (M + D)) := by
            have hcM : c / M ≤ 1 := (div_le_one hM_pos).mpr hM
            have hrew : a * c / (B * M * (M + D)) = (a / (B * (M + D))) * (c / M) := by
              field_simp [ne_of_gt hB, ne_of_gt hM_pos, ne_of_gt hMD_pos]
            rw [hrew]
            exact mul_le_of_le_one_right (by positivity) hcM
          have h2' : a / (B * (M + D)) ≤ a / (b * flow a c hc b u' H) :=
            div_le_div_of_nonneg_left (le_of_lt ha) (mul_pos hb (lt_trans hc hfu'_gt))
              (mul_le_mul hbB hfu'_le (le_of_lt (lt_trans hc hfu'_gt)) (le_of_lt hB))
          exact h1'.trans h2'
        have hrew2 : -(a / b) * ((flow a c hc b u' H - c) / flow a c hc b u' H) =
            -(a / (b * flow a c hc b u' H)) * (flow a c hc b u' H - c) := by ring
        rw [hrew2]
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hinner (le_of_lt (Real.exp_pos _))
    have hanti : AntitoneOn gfn (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun H hH => (hderiv_g H hH).continuousAt.continuousWithinAt)
        (fun H hH => (hderiv_g H (interior_subset hH)).differentiableAt.differentiableWithinAt)
        (fun H hH => by rw [(hderiv_g H (interior_subset hH)).deriv]; exact hderiv_le H (interior_subset hH))
    have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hg0 : gfn 0 = u' - u := by
      simp [gfn, d, flow_zero_time hc hu, flow_zero_time hc (hu.trans (le_of_lt huu'))]
    rw [hg0] at hle
    have hexp_pos : 0 < Real.exp κ := Real.exp_pos κ
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (-κ)))
    simp only [gfn, mul_one, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul
  · have huc' : c < u := lt_of_not_ge huc
    have hu'c : c < u' := lt_trans huc' huu'
    have hderiv_g : ∀ H ∈ Icc (0 : ℝ) 1,
        HasDerivAt gfn
          ((-(a / b) * (1 - c / flow a c hc b u' H) +
            (a / b) * (1 - c / flow a c hc b u H) + κ * d H) * Real.exp (κ * H)) H := by
      intro H _
      have hdH : HasDerivAt d
          (-(a / b) * (1 - c / flow a c hc b u' H) - -(a / b) * (1 - c / flow a c hc b u H)) H :=
        (flow_hasDerivAt hc hu'c H).sub (flow_hasDerivAt hc huc' H)
      have hexp : HasDerivAt (fun s => Real.exp (κ * s)) (κ * Real.exp (κ * H)) H := by
        have h := (Real.hasDerivAt_exp (κ * H)).comp H ((hasDerivAt_id H).const_mul κ)
        exact (by simpa [Function.comp_def, mul_comm] using h :
          HasDerivAt (fun s => Real.exp (κ * s)) (κ * Real.exp (κ * H)) H)
      refine (hdH.mul hexp).congr_deriv ?_
      ring
    have hderiv_le : ∀ H ∈ Icc (0 : ℝ) 1,
        (-(a / b) * (1 - c / flow a c hc b u' H) +
          (a / b) * (1 - c / flow a c hc b u H) + κ * d H) * Real.exp (κ * H) ≤ 0 := by
      intro H hH
      have hfu_pos : 0 < flow a c hc b u H := lt_of_lt_of_le hc (flow_ge_c hc b u H)
      have hfu'_pos : 0 < flow a c hc b u' H := lt_of_lt_of_le hc (flow_ge_c hc b u' H)
      have hfu_le : flow a c hc b u H ≤ M := (hflow_anti (le_of_lt huc') hH.1).trans huM
      have hfu'_le : flow a c hc b u' H ≤ M + D := (hflow_anti (le_of_lt hu'c) hH.1).trans (by linarith)
      have hdH_eq :
          -(a / b) * (1 - c / flow a c hc b u' H) + (a / b) * (1 - c / flow a c hc b u H) =
          -(a * c / (b * flow a c hc b u H * flow a c hc b u' H)) * d H := by
        dsimp [d]
        field_simp [ne_of_gt hb, ne_of_gt hfu_pos, ne_of_gt hfu'_pos]
        ring
      rw [hdH_eq]
      have hκ_le : κ ≤ a * c / (b * flow a c hc b u H * flow a c hc b u' H) := by
        dsimp [κ]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have h1 : b * flow a c hc b u H ≤ B * M := mul_le_mul hbB hfu_le (le_of_lt hfu_pos) (le_of_lt hB)
        exact mul_le_mul h1 hfu'_le (le_of_lt hfu'_pos) (by positivity)
      have hinner : -(a * c / (b * flow a c hc b u H * flow a c hc b u' H)) * d H + κ * d H ≤ 0 := by
        nlinarith [hd_pos H]
      exact mul_nonpos_of_nonpos_of_nonneg hinner (le_of_lt (Real.exp_pos _))
    have hanti : AntitoneOn gfn (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun H hH => (hderiv_g H hH).continuousAt.continuousWithinAt)
        (fun H hH => (hderiv_g H (interior_subset hH)).differentiableAt.differentiableWithinAt)
        (fun H hH => by rw [(hderiv_g H (interior_subset hH)).deriv]; exact hderiv_le H (interior_subset hH))
    have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hg0 : gfn 0 = u' - u := by
      simp [gfn, d, flow_zero_time hc hu, flow_zero_time hc (hu.trans (le_of_lt huu'))]
    rw [hg0] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (-κ)))
    simp only [gfn, mul_one, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul

/-- Convergence of `uFwd` from every starting value `u₀ ≥ c` to `uStar (T^[n] ω)`. -/
theorem theorem1_part_i_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (T : Ω ≃ᵐ Ω) (hT : Ergodic T μ)
    {b₀ E₀ uStar : Ω → ℝ}
    (hb_meas : Measurable b₀) (hE_meas : Measurable E₀) (hu_meas : Measurable uStar)
    (hb_pos : ∀ ω, 0 < b₀ ω) (hE_nn : ∀ ω, 0 ≤ E₀ ω)
    (hu_ge : ∀ᵐ ω ∂μ, c ≤ uStar ω)
    (hu_rec : ∀ᵐ ω ∂μ, uStar (T ω) = phi a c hc (b₀ ω) (uStar ω) (E₀ ω))
    (hE_pos_prob : ∃ (M B : ℝ), c ≤ M ∧ 0 < B ∧
      0 < ∫ ω, ({ω' | uStar ω' ≤ M ∧ b₀ ω' ≤ B ∧ 1 ≤ E₀ ω'} : Set Ω).indicator
        (fun _ => (1 : ℝ)) ω ∂μ)
    {u₀ : ℝ} (hu₀ : c ≤ u₀) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => |uFwd a c hc T b₀ E₀ n ω u₀ - uStar (T^[n] ω)|) atTop (𝓝 0) := by
  obtain ⟨M, B, hM, hB, hpos_int⟩ := hE_pos_prob
  let G : Set Ω := {ω' | uStar ω' ≤ M ∧ b₀ ω' ≤ B ∧ 1 ≤ E₀ ω'}
  let ind : Ω → ℝ := G.indicator (fun _ => (1 : ℝ))
  have hG_meas : MeasurableSet G :=
    (hu_meas measurableSet_Iic).inter
      ((hb_meas measurableSet_Iic).inter (hE_meas measurableSet_Ici))
  have hind_meas : Measurable ind := measurable_const.indicator hG_meas
  have hind_int : Integrable ind μ := (integrable_const (1 : ℝ)).indicator hG_meas
  have htop := ergodic_birkhoffSum_tendsto_atTop hT hind_meas hind_int hpos_int
  have hu_ge_all : ∀ᵐ ω ∂μ, ∀ n : ℕ, c ≤ uStar (T^[n] ω) :=
    ae_all_iff.mpr fun n => (hT.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae hu_ge
  have hu_rec_all : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      uStar (T^[n + 1] ω) = phi a c hc (b₀ (T^[n] ω)) (uStar (T^[n] ω)) (E₀ (T^[n] ω)) :=
    ae_all_iff.mpr fun n => by
      have := (hT.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae hu_rec
      filter_upwards [this] with ω hω
      simpa [Function.iterate_succ_apply'] using hω
  filter_upwards [htop, hu_ge_all, hu_rec_all] with ω hω_top hω_ge hω_rec
  let D₀ : ℝ := |u₀ - uStar ω|
  have hD₀ : 0 ≤ D₀ := abs_nonneg _
  let κ : ℝ := a * c / (B * (M + D₀) * (M + D₀ + D₀))
  have hκ_pos : 0 < κ := by
    have hM_pos : 0 < M := lt_of_lt_of_le hc hM
    dsimp [κ]; positivity
  -- By induction: |uFwd n - uStar (T^n)| ≤ D₀ * exp(-κ * birkhoffSum T ind n ω)
  have hbound : ∀ n : ℕ,
      |uFwd a c hc T b₀ E₀ n ω u₀ - uStar (T^[n] ω)| ≤
        D₀ * Real.exp (-κ * birkhoffSum T ind n ω) := by
    intro n
    induction n with
    | zero => simp [uFwd, D₀, birkhoffSum_zero]
    | succ n ih =>
      set v1 : ℝ := uFwd a c hc T b₀ E₀ n ω u₀
      set v2 : ℝ := uStar (T^[n] ω)
      set bn : ℝ := b₀ (T^[n] ω)
      set En : ℝ := E₀ (T^[n] ω)
      have hv1 : c ≤ v1 := uFwd_ge_c hc T b₀ E₀ n ω hu₀
      have hv2 : c ≤ v2 := hω_ge n
      have hbn : 0 < bn := hb_pos (T^[n] ω)
      have hEn : 0 ≤ En := hE_nn (T^[n] ω)
      have hstep_eq : |uFwd a c hc T b₀ E₀ (n + 1) ω u₀ - uStar (T^[n + 1] ω)| =
          |phi a c hc bn v1 En - phi a c hc bn v2 En| := by
        simp only [uFwd, hω_rec n, v1, v2, bn, En]
      rw [hstep_eq]
      have hsum_succ : birkhoffSum T ind (n + 1) ω = birkhoffSum T ind n ω + ind (T^[n] ω) := by
        unfold birkhoffSum; rw [Finset.sum_range_succ]
      rw [hsum_succ]
      have hnonexp : |phi a c hc bn v1 En - phi a c hc bn v2 En| ≤ |v1 - v2| := by
        rcases lt_trichotomy v1 v2 with hlt | heq | hgt
        · rcases eq_or_lt_of_le hEn with hEn0 | hEpos
          · rw [← hEn0]; simp [phi, flow_zero_time hc hv1, flow_zero_time hc hv2]
          · obtain ⟨hp, hlt'⟩ := phi_contraction ha hc hbn hv1 hlt hEpos
            rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
        · rw [heq]; simp
        · rcases eq_or_lt_of_le hEn with hEn0 | hEpos
          · rw [← hEn0]; simp [phi, flow_zero_time hc hv1, flow_zero_time hc hv2]
          · obtain ⟨hp, hlt'⟩ := phi_contraction ha hc hbn hv2 hgt hEpos
            rw [abs_of_pos hp, abs_of_pos (by linarith)]; linarith
      by_cases hmem : T^[n] ω ∈ G
      · have hind1 : ind (T^[n] ω) = 1 := Set.indicator_of_mem hmem _
        rw [hind1]
        have hEn1 : 1 ≤ En := hmem.2.2
        have hbnB : bn ≤ B := hmem.2.1
        have hv2M : v2 ≤ M := hmem.1
        have hdv_le : |v1 - v2| ≤ D₀ :=
          ih.trans (by
            have hsum_nn : 0 ≤ birkhoffSum T ind n ω :=
              Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
            have hexp_le : Real.exp (-κ * birkhoffSum T ind n ω) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            nlinarith)
        have hcontr : |phi a c hc bn v1 En - phi a c hc bn v2 En| ≤
            |v1 - v2| * Real.exp (-κ) := by
          rcases lt_trichotomy v1 v2 with hlt | heq | hgt
          · have hmin_le : v1 ≤ M + D₀ := by linarith [(abs_le.mp hdv_le).2]
            have hfl := flow_diff_le_mul_exp ha hc hbn hbnB (by linarith : c ≤ M + D₀) hD₀
              hv1 hmin_le hlt (by rw [abs_of_neg (by linarith)] at hdv_le; linarith) hEn1
            have hpos := sub_pos.mpr (phi_strictMonoOn (a := a) hc bn En hv1 hv2 hlt)
            rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
            simpa [phi, κ] using hfl
          · rw [heq]; simp
          · have hmin_le : v2 ≤ M + D₀ := by linarith
            have hfl := flow_diff_le_mul_exp ha hc hbn hbnB (by linarith : c ≤ M + D₀) hD₀
              hv2 hmin_le hgt (by rw [abs_of_pos (by linarith)] at hdv_le; linarith) hEn1
            have hpos := sub_pos.mpr (phi_strictMonoOn (a := a) hc bn En hv2 hv1 hgt)
            rw [abs_of_pos hpos, abs_of_pos (by linarith)]
            simpa [phi, κ] using hfl
        calc |phi a c hc bn v1 En - phi a c hc bn v2 En|
            ≤ |v1 - v2| * Real.exp (-κ) := hcontr
          _ ≤ (D₀ * Real.exp (-κ * birkhoffSum T ind n ω)) * Real.exp (-κ) :=
              mul_le_mul_of_nonneg_right ih (le_of_lt (Real.exp_pos _))
          _ = D₀ * Real.exp (-κ * (birkhoffSum T ind n ω + 1)) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
      · have hind0 : ind (T^[n] ω) = 0 := Set.indicator_of_notMem hmem _
        rw [hind0, add_zero]
        exact hnonexp.trans ih
  have htend0 : Tendsto (fun n => D₀ * Real.exp (-κ * birkhoffSum T ind n ω)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun n => -κ * birkhoffSum T ind n ω) atTop atBot :=
      hω_top.const_mul_atTop_of_neg (by linarith)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hbot).const_mul D₀
  exact squeeze_zero (fun _ => abs_nonneg _) hbound htend0

/-! ## Step 4: Continuous-time suspension, Palm probability measure, and eq. (18) -/

/-- Exact cumulative intensity on `[0, t]` between two events starting from `u ≥ c`
with covariate weight `b > 0`:
`H(t) = b * (c * t + (u - c) / a * (1 - exp(-a * t)))`. -/
def cumInt (a c b u t : ℝ) : ℝ :=
  b * (c * t + (u - c) / a * (1 - Real.exp (-a * t)))

lemma cumInt_zero (a c b u : ℝ) : cumInt a c b u 0 = 0 := by
  simp [cumInt]

lemma cumInt_hasDerivAt {a c b u : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (cumInt a c b u) (b * (c + (u - c) * Real.exp (-a * t))) t := by
  unfold cumInt
  have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-a * s)) (a * Real.exp (-a * t)) t := by
    have he : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
      have h := (Real.hasDerivAt_exp (-a * t)).comp t ((hasDerivAt_id t).const_mul (-a))
      exact (by simpa [Function.comp_def, mul_comm] using h :
        HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (-a * Real.exp (-a * t)) t)
    have h := (hasDerivAt_const t (1 : ℝ)).sub he
    exact (by simpa [Pi.sub_def] using h :
      HasDerivAt (fun s : ℝ => 1 - Real.exp (-a * s)) (a * Real.exp (-a * t)) t)
  have h3 := (h1.add (h2.const_mul ((u - c) / a))).const_mul b
  refine h3.congr_deriv ?_
  field_simp [ha]

lemma cumInt_strictMono {a c b u : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) (hu : c ≤ u) :
    StrictMono (cumInt a c b u) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(cumInt_hasDerivAt (ne_of_gt ha) t).deriv]
  have : 0 ≤ (u - c) * Real.exp (-a * t) :=
    mul_nonneg (sub_nonneg.mpr hu) (le_of_lt (Real.exp_pos _))
  nlinarith

lemma cumInt_ge_linear {a c b u t : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : c ≤ u) (ht : 0 ≤ t) :
    b * c * t ≤ cumInt a c b u t := by
  unfold cumInt
  have h1 : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : 0 ≤ (u - c) / a * (1 - Real.exp (-a * t)) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hu) (le_of_lt ha)) (by linarith)
  nlinarith

lemma cumInt_surjOn {a c b u : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) (hu : c ≤ u) :
    SurjOn (cumInt a c b u) (Ici 0) (Ici 0) := by
  intro E hE
  have hhi : E ≤ cumInt a c b u (E / (b * c)) := by
    have := cumInt_ge_linear ha hb hu (div_nonneg hE (by positivity : 0 ≤ b * c))
    have hrew : b * c * (E / (b * c)) = E := mul_div_cancel₀ E (by positivity)
    linarith
  have hcont : ContinuousOn (cumInt a c b u) (Icc 0 (E / (b * c))) :=
    fun t _ => (cumInt_hasDerivAt (ne_of_gt ha) t).continuousAt.continuousWithinAt
  have hmem : E ∈ Icc (cumInt a c b u 0) (cumInt a c b u (E / (b * c))) := by
    rw [cumInt_zero]; exact ⟨hE, hhi⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (div_nonneg hE (by positivity)) hcont hmem
  exact ⟨t, ht.1, hteq⟩

/-- Exact inter-arrival time `τ(a, c, b, u, E) ≥ 0` solving `cumInt a c b u τ = E`. -/
def tau (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (b u E : ℝ) : ℝ :=
  if h : 0 < b ∧ c ≤ u ∧ 0 ≤ E then
    Classical.choose (cumInt_surjOn ha hc h.1 h.2.1 h.2.2)
  else 0

lemma tau_nonneg {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b u E : ℝ) :
    0 ≤ tau a c ha hc b u E := by
  unfold tau
  split_ifs with h
  · exact (Classical.choose_spec (cumInt_surjOn ha hc h.1 h.2.1 h.2.2)).1
  · exact le_rfl

lemma cumInt_tau {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {b u E : ℝ}
    (hb : 0 < b) (hu : c ≤ u) (hE : 0 ≤ E) :
    cumInt a c b u (tau a c ha hc b u E) = E := by
  unfold tau
  rw [dif_pos ⟨hb, hu, hE⟩]
  exact (Classical.choose_spec (cumInt_surjOn ha hc hb hu hE)).2

lemma tau_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {b u E : ℝ}
    (hb : 0 < b) (hu : c ≤ u) (hE : 0 < E) :
    0 < tau a c ha hc b u E := by
  have hnn := tau_nonneg ha hc b u E
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · have := cumInt_tau ha hc hb hu (le_of_lt hE)
    rw [← h0, cumInt_zero] at this
    linarith
  · exact hpos

lemma tau_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {b u E : ℝ}
    (hb : 0 < b) (hu : c ≤ u) (hE : 0 ≤ E) :
    tau a c ha hc b u E ≤ E / (c * b) := by
  have hlin := cumInt_ge_linear ha hb hu (tau_nonneg ha hc b u E)
  rw [cumInt_tau ha hc hb hu hE] at hlin
  rw [le_div_iff₀ (mul_pos hc hb)]
  linarith

/-- Exact link between the clock-time flow and calendar time:
`flow a c hc b u E = c + (u - c) * exp(-a * tau a c ha hc b u E)`. -/
theorem flow_eq_exp_tau {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {b u E : ℝ}
    (hb : 0 < b) (hu : c ≤ u) (hE : 0 ≤ E) :
    flow a c hc b u E = c + (u - c) * Real.exp (-a * tau a c ha hc b u E) := by
  by_cases huc : u ≤ c
  · have hu_eq : u = c := le_antisymm huc hu
    rw [flow_eq_c_of_le hc huc, hu_eq]; simp
  · have huc' : c < u := lt_of_not_ge huc
    let F : ℝ → ℝ := fun t => psi c ((u - c) * Real.exp (-a * t)) + (a / b) * cumInt a c b u t
    have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
      intro t
      have hx_pos : 0 < (u - c) * Real.exp (-a * t) :=
        mul_pos (sub_pos.mpr huc') (Real.exp_pos _)
      have harg : HasDerivAt (fun s : ℝ => (u - c) * Real.exp (-a * s))
          (-a * ((u - c) * Real.exp (-a * t))) t := by
        have he : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
          have h := (Real.hasDerivAt_exp (-a * t)).comp t ((hasDerivAt_id t).const_mul (-a))
          exact (by simpa [Function.comp_def, mul_comm] using h :
            HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (-a * Real.exp (-a * t)) t)
        simpa [mul_assoc, mul_left_comm, mul_comm] using he.const_mul (u - c)
      have h1 : HasDerivAt (fun s => psi c ((u - c) * Real.exp (-a * s)))
          ((1 + c / ((u - c) * Real.exp (-a * t))) * (-a * ((u - c) * Real.exp (-a * t)))) t := by
        have h := HasDerivAt.comp t (h₂ := psi c) (psi_hasDerivAt hx_pos) harg
        exact by simpa [Function.comp_def] using h
      have h2 : HasDerivAt (fun s => (a / b) * cumInt a c b u s)
          ((a / b) * (b * (c + (u - c) * Real.exp (-a * t)))) t :=
        (cumInt_hasDerivAt (ne_of_gt ha) t).const_mul (a / b)
      refine (h1.add h2).congr_deriv ?_
      field_simp [ne_of_gt hb, ne_of_gt hx_pos]
      ring
    have hF_const : F (tau a c ha hc b u E) = F 0 :=
      is_const_of_deriv_eq_zero (fun t => (hF_deriv t).differentiableAt)
        (fun t => (hF_deriv t).deriv) (tau a c ha hc b u E) 0
    simp only [F, cumInt_tau ha hc hb hu hE, cumInt_zero, mul_zero, add_zero, neg_zero,
      Real.exp_zero, mul_one] at hF_const
    have hpsi_eq : psi c ((u - c) * Real.exp (-a * tau a c ha hc b u E)) =
        psi c (u - c) - (a / b) * E := by linarith
    unfold flow
    rw [ite_eq_right huc, ← hpsi_eq,
      psiInv_psi hc (mul_pos (sub_pos.mpr huc') (Real.exp_pos _))]

/-- The undergraph `{(ω, s) | 0 ≤ s < τ ω}` for the Palm suspension space. -/
def underGraph {Ω : Type*} (τ : Ω → ℝ) : Set (Ω × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 < τ p.1}

lemma underGraph_measurableSet {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → ℝ}
    (hτ : Measurable τ) : MeasurableSet (underGraph τ) := by
  have h1 : MeasurableSet {p : Ω × ℝ | 0 ≤ p.2} := measurable_snd measurableSet_Ici
  have h2 : MeasurableSet {p : Ω × ℝ | p.2 < τ p.1} :=
    measurableSet_lt measurable_snd (hτ.comp measurable_fst)
  exact h1.inter h2

/-- The normalised Palm suspension measure on `Ω × ℝ`:
`μSusp = (E[τ])⁻¹ · (μ ⊗ volume) |_{0 ≤ s < τ ω}`. -/
def suspMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → ℝ) :
    Measure (Ω × ℝ) :=
  (ENNReal.ofReal (∫ ω, τ ω ∂μ))⁻¹ • ((μ.prod volume).restrict (underGraph τ))

/-- If `τ ≥ 0` is measurable and integrable with `0 < E[τ]`, then `suspMeasure μ τ`
is a probability measure on `Ω × ℝ`. -/
theorem suspMeasure_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Ω → ℝ} (hτ_meas : Measurable τ) (hτ_int : Integrable τ μ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) (hτ_pos : 0 < ∫ ω, τ ω ∂μ) :
    IsProbabilityMeasure (suspMeasure μ τ) := by
  constructor
  unfold suspMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  have hprod : (μ.prod volume) (underGraph τ) = ENNReal.ofReal (∫ ω, τ ω ∂μ) := by
    rw [Measure.prod_apply (underGraph_measurableSet hτ_meas)]
    have hsec : ∀ ω, volume (Prod.mk ω ⁻¹' underGraph τ) = ENNReal.ofReal (τ ω) := by
      intro ω
      have heq : Prod.mk ω ⁻¹' underGraph τ = Ico (0 : ℝ) (τ ω) := by
        ext s; simp [underGraph]
      rw [heq, Real.volume_Ico, sub_zero]
    simp_rw [hsec]
    rw [← ofReal_integral_eq_lintegral_ofReal hτ_int (ae_of_all _ hτ_nn)]
  rw [hprod]
  exact ENNReal.inv_mul_cancel
    (ne_of_gt (ENNReal.ofReal_pos.mpr hτ_pos)) ENNReal.ofReal_ne_top

/-- Exact telescoping identity for eq. (18) along any sequence of event times `T_k`:
between events `u` decays as `c + (u_k - c) exp(-a (t - T_k))`, and at each event jumps by `1`.
Hence `u(t) - c - ∑_{k=0}^{n-1} exp(-a (t - T_{-k})) = (u_{-n} - c) exp(-a (t - T_{-n}))`. -/
theorem eq18_telescoping {a c : ℝ} (u : ℤ → ℝ) (tseq : ℤ → ℝ)
    (hjump : ∀ k : ℤ, u (k + 1) = c + (u k - c) * Real.exp (-a * (tseq (k + 1) - tseq k)) + 1)
    (t : ℝ) (n : ℕ) :
    c + (u 0 - c) * Real.exp (-a * (t - tseq 0)) - c -
      ∑ k ∈ Finset.range n, Real.exp (-a * (t - tseq (-(k : ℤ)))) =
      (u (-(n : ℤ)) - c) * Real.exp (-a * (t - tseq (-(n : ℤ)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hj := hjump (-(n + 1 : ℤ))
    have hidx : -(n + 1 : ℤ) + 1 = -(n : ℤ) := by omega
    rw [hidx] at hj
    have hexp_mul :
        Real.exp (-a * (tseq (-(n : ℤ)) - tseq (-(n + 1 : ℤ)))) *
          Real.exp (-a * (t - tseq (-(n : ℤ)))) =
        Real.exp (-a * (t - tseq (-(n + 1 : ℤ)))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstep : (u (-(n : ℤ)) - c) * Real.exp (-a * (t - tseq (-(n : ℤ)))) -
        Real.exp (-a * (t - tseq (-(n : ℤ)))) =
        (u (-(n + 1 : ℤ)) - c) * Real.exp (-a * (t - tseq (-(n + 1 : ℤ)))) := by
      rw [hj]
      have h1 : (c + (u (-(n + 1 : ℤ)) - c) *
            Real.exp (-a * (tseq (-(n : ℤ)) - tseq (-(n + 1 : ℤ)))) + 1 - c) =
          (u (-(n + 1 : ℤ)) - c) *
            Real.exp (-a * (tseq (-(n : ℤ)) - tseq (-(n + 1 : ℤ)))) + 1 := by ring
      rw [h1, add_mul, one_mul, mul_assoc, hexp_mul]
      ring
    have hcast : -((n + 1 : ℕ) : ℤ) = -(n + 1 : ℤ) := by omega
    rw [hcast]
    have h2 : ∑ k ∈ Finset.range n, Real.exp (-a * (t - tseq (-(k : ℤ)))) +
        Real.exp (-a * (t - tseq (-(n : ℤ)))) =
        (∑ k ∈ Finset.range n, Real.exp (-a * (t - tseq (-(k : ℤ))))) +
        Real.exp (-a * (t - tseq (-(n : ℤ)))) := rfl
    linarith [ih, hstep]

/-! ## Concrete non-vacuity example (`b ∈ {1/2, 7/2}` equally likely, `c = 1`, `a = 1` and `a = 3/4`)

Uses the 2-state ergodic system `Ω = Bool` with uniform probability `(1/2, 1/2)`,
shift `T = Equiv.boolNot`, `b₀ false = 1/2`, `b₀ true = 7/2`, and `E₀ _ = 1`.
Here:
- arithmetic mean `E[b₀] = 2`,
- harmonic mean `1 / E[1/b₀] = 7/8` (since `E[1/b₀] = 8/7`),
- for `a = 1`: `a * E[1/b₀] = 8/7 > 1` while `a = 1 ≤ 2 = E[b₀]` (supercritical,
  demonstrating all hypotheses of `theorem1_part_i_stationary`,
  `theorem1_part_i_convergence`, and `theorem1_part_iii_jensen`),
- for `a = 3/4`: `a * E[1/b₀] = 6/7 < 1` (subcritical, demonstrating all hypotheses
  of `theorem1_part_ii_transient`),
- and `suspMeasure_isProbabilityMeasure` holds for `τ(ω) = tau 1 1 _ _ (b₀ ω) (uStar ω) 1`.

Note: this concrete witness uses a deterministic alternating (`Bool`) covariate and
deterministic `E₀ = 1` to certify non-vacuity of all hypotheses in the discrete theorems;
the stochastic i.i.d. `Exp(1)` case satisfies the same hypotheses once product ergodicity
of `T₁ × T₂` is supplied.
-/

def exMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true

lemma exMeasure_isProb : IsProbabilityMeasure exMeasure := by
  constructor
  simp [exMeasure, Measure.add_apply, Measure.smul_apply]
  rw [← ENNReal.inv_two_add_inv_two]

def exShift : Bool ≃ᵐ Bool :=
  { toEquiv := Equiv.boolNot
    measurable_toFun := Measurable.of_discrete
    measurable_invFun := Measurable.of_discrete }

lemma exShift_measurePreserving : MeasurePreserving exShift exMeasure exMeasure := by
  have : IsProbabilityMeasure exMeasure := exMeasure_isProb
  refine ⟨exShift.measurable, ?_⟩
  ext s _
  rw [Measure.map_apply exShift.measurable (MeasurableSet.of_discrete)]
  simp only [exMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ (exShift.measurable MeasurableSet.of_discrete)]
  change (1 / 2 : ENNReal) * s.indicator 1 (exShift false) +
      (1 / 2 : ENNReal) * s.indicator 1 (exShift true) =
      (1 / 2 : ENNReal) * s.indicator 1 false + (1 / 2 : ENNReal) * s.indicator 1 true
  simp [exShift, add_comm]

lemma exShift_ergodic : Ergodic exShift exMeasure := by
  have : IsProbabilityMeasure exMeasure := exMeasure_isProb
  refine ⟨exShift_measurePreserving, ⟨fun s hs hinv => ?_⟩⟩
  have hmem : ∀ b : Bool, b ∈ s ↔ (!b) ∈ s := by
    intro b
    have h0 : exMeasure (symmDiff (exShift ⁻¹' s) s) = 0 := by
      have ⟨h1, h2⟩ := ae_eq_set.mp hinv
      exact measure_union_null h1 h2
    have hpos : ∀ x : Bool, 0 < exMeasure {x} := fun x => by
      cases x <;> simp [exMeasure, Measure.add_apply, Measure.smul_apply]
    have hnot : b ∉ symmDiff (exShift ⁻¹' s) s := by
      intro hb
      have hle : exMeasure {b} ≤ exMeasure (symmDiff (exShift ⁻¹' s) s) :=
        measure_mono (Set.singleton_subset_iff.mpr hb)
      rw [h0] at hle
      exact ne_of_gt (hpos b) (le_antisymm hle zero_le)
    simp only [Set.mem_symmDiff, Set.mem_preimage, exShift, MeasurableEquiv.coe_mk,
      Equiv.boolNot_apply, not_or, not_and, not_not] at hnot
    exact ⟨hnot.2, hnot.1⟩
  by_cases hf : false ∈ s
  · have ht : true ∈ s := (hmem false).mp hf
    have heq : s = univ := by ext x; cases x <;> simp [hf, ht]
    rw [heq]; exact eventuallyEmptyOrUniv_iff'.mpr (Or.inr (by rfl))
  · have ht : true ∉ s := fun h => hf ((hmem true).mp h)
    have heq : s = ∅ := by ext x; cases x <;> simp [hf, ht]
    rw [heq]; exact eventuallyEmptyOrUniv_iff'.mpr (Or.inl (by rfl))

def exB (x : Bool) : ℝ := if x then 7 / 2 else 1 / 2

lemma exB_pos (x : Bool) : 0 < exB x := by
  cases x <;> norm_num [exB]

lemma exB_integral : ∫ x, exB x ∂exMeasure = 2 := by
  have : IsProbabilityMeasure exMeasure := exMeasure_isProb
  have hf1 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac false) := by
    constructor; simp
  have hf2 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac true) := by
    constructor; simp
  rw [exMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [exB, ENNReal.toReal_inv]

lemma exB_inv_integral : ∫ x, (1 / exB x) ∂exMeasure = 8 / 7 := by
  have : IsProbabilityMeasure exMeasure := exMeasure_isProb
  have hf1 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac false) := by
    constructor; simp
  have hf2 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac true) := by
    constructor; simp
  rw [exMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [exB, ENNReal.toReal_inv]

/-- Concrete instantiation of Theorem 1(i), convergence, and Jensen for `a = 1, c = 1,
b ∈ {1/2, 7/2}` (harmonic mean `7/8 < 1 < 2 = E[b]`), proving non-vacuity. -/
theorem example_supercritical_nonvacuous :
    let _ : IsProbabilityMeasure exMeasure := exMeasure_isProb
    let uStar : Bool → ℝ := fun ω => ⨆ n : ℕ, uBack 1 1 one_pos exShift exB (fun _ => 1) n ω
    (1 / 2 : ℝ) < (∫ x, (1 / exB x) ∂exMeasure) ∧
    (∫ x, exB x ∂exMeasure) = 2 ∧
    (∫ x, (1 / exB x) ∂exMeasure) = 8 / 7 ∧
    (∀ᵐ ω ∂exMeasure, BddAbove (range fun n => uBack 1 1 one_pos exShift exB (fun _ => 1) n ω)) ∧
    (∀ᵐ ω ∂exMeasure, 1 ≤ uStar ω) ∧
    (∀ᵐ ω ∂exMeasure, uStar (exShift ω) = phi 1 1 one_pos (exB ω) (uStar ω) 1) ∧
    (∀ u₀ : ℝ, 1 ≤ u₀ → ∀ᵐ ω ∂exMeasure,
      Tendsto (fun n => |uFwd 1 1 one_pos exShift exB (fun _ => 1) n ω u₀ - uStar (exShift^[n] ω)|)
        atTop (𝓝 0)) := by
  have : IsProbabilityMeasure exMeasure := exMeasure_isProb
  have huniv_bool : ({false, true} : Set Bool) = univ := by ext x; cases x <;> simp
  have hsuper : 1 < (1 : ℝ) * ∫ x, (1 / exB x) ∂exMeasure := by rw [exB_inv_integral]; norm_num
  have hpart1 := theorem1_part_i_stationary one_pos one_pos exShift exShift_ergodic
    Measurable.of_discrete measurable_const exB_pos (fun _ => zero_le_one)
    (fun _ => Integrable.of_finite)
    (fun θ => by
      rw [integral_sub (integrable_const _) (Integrable.of_finite)]
      rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      simp [integral_const_mul, div_eq_mul_inv])
    hsuper
  refine ⟨by rw [exB_inv_integral]; norm_num, exB_integral, exB_inv_integral,
    hpart1.1, hpart1.2.1, hpart1.2.2.2, ?_⟩
  intro u₀ hu₀
  refine theorem1_part_i_convergence one_pos one_pos exShift exShift_ergodic
    Measurable.of_discrete measurable_const Measurable.of_discrete
    exB_pos (fun _ => zero_le_one) hpart1.2.1 hpart1.2.2.2 ?_ hu₀
  let uStar : Bool → ℝ := fun ω => ⨆ n : ℕ, uBack 1 1 one_pos exShift exB (fun _ => 1) n ω
  refine ⟨max (uStar false) (uStar true) + 1, 7 / 2, ?_, by norm_num, ?_⟩
  · have hge := hpart1.2.1
    have hpos : ∀ x : Bool, 0 < exMeasure {x} := fun x => by
      cases x <;> simp [exMeasure, Measure.add_apply, Measure.smul_apply]
    have hfalse : 1 ≤ uStar false := by
      by_contra h
      have hle : exMeasure {false} ≤ exMeasure {ω | ¬ 1 ≤ uStar ω} :=
        measure_mono (Set.singleton_subset_iff.mpr h)
      have h0 : exMeasure {ω | ¬ 1 ≤ uStar ω} = 0 := ae_iff.mp hge
      rw [h0] at hle
      exact ne_of_gt (hpos false) (le_antisymm hle zero_le)
    exact le_trans hfalse (le_trans (le_max_left _ _) (by linarith))
  · have hall : {ω' : Bool | uStar ω' ≤ max (uStar false) (uStar true) + 1 ∧
        exB ω' ≤ 7 / 2 ∧ 1 ≤ (1 : ℝ)} = univ := by
      ext x; cases x
      · simp [exB]; constructor
        · linarith [le_max_left (uStar false) (uStar true)]
        · norm_num
      · simp [exB]; linarith [le_max_right (uStar false) (uStar true)]
    rw [hall, Set.indicator_univ, integral_const, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, mul_one]
    exact one_pos

/-- Concrete instantiation of Theorem 1(ii) for `a = 3/4 < 7/8`, `c = 1`, `b ∈ {1/2, 7/2}`. -/
theorem example_subcritical_nonvacuous :
    let _ : IsProbabilityMeasure exMeasure := exMeasure_isProb
    (∀ u₀ : ℝ, ∀ᵐ ω ∂exMeasure,
      Tendsto (fun n => uFwd (3 / 4) 1 one_pos exShift exB (fun _ => 1) n ω u₀) atTop atTop) ∧
    (¬ ∃ v : Bool → ℝ, Measurable v ∧
      (∀ᵐ ω ∂exMeasure, v (exShift ω) = phi (3 / 4) 1 one_pos (exB ω) (v ω) 1)) := by
  have : IsProbabilityMeasure exMeasure := exMeasure_isProb
  have huniv_bool : ({false, true} : Set Bool) = univ := by ext x; cases x <;> simp
  refine theorem1_part_ii_transient (by norm_num) one_pos exShift exShift_ergodic
    Measurable.of_discrete measurable_const exB_pos (fun _ => zero_le_one)
    Integrable.of_finite
    (by
      rw [integral_sub (integrable_const _) (Integrable.of_finite)]
      rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      simp [integral_const_mul, div_eq_mul_inv])
    (by rw [exB_inv_integral]; norm_num)

#print axioms example_supercritical_nonvacuous
#print axioms example_subcritical_nonvacuous
/-! ## Step 4b(A): Suspension flow, its invariance, a.s. eq. (18) limit, and time-change intensity -/

section SuspensionFlow

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Forward cumulative sum of inter-arrival times: `S⁺_k(ω) = ∑_{j < k} τ(T^j ω)`. -/
def sumTauPos (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  birkhoffSum T τ k ω

/-- Backward cumulative sum of inter-arrival times: `S⁻_k(ω) = ∑_{j < k} τ(T^{-(j+1)} ω)`. -/
def sumTauNeg (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  birkhoffSum T.symm (fun w => τ (T.symm w)) k ω

lemma sumTauPos_zero (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (ω : Ω) : sumTauPos T τ 0 ω = 0 := by
  simp [sumTauPos, birkhoffSum_zero]

lemma sumTauNeg_zero (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (ω : Ω) : sumTauNeg T τ 0 ω = 0 := by
  simp [sumTauNeg, birkhoffSum_zero]

lemma sumTauPos_succ (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (k : ℕ) (ω : Ω) :
    sumTauPos T τ (k + 1) ω = sumTauPos T τ k ω + τ (T^[k] ω) := by
  unfold sumTauPos birkhoffSum
  rw [Finset.sum_range_succ]

lemma sumTauNeg_succ (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (k : ℕ) (ω : Ω) :
    sumTauNeg T τ (k + 1) ω = sumTauNeg T τ k ω + τ (T.symm^[k + 1] ω) := by
  unfold sumTauNeg birkhoffSum
  rw [Finset.sum_range_succ, Function.iterate_succ_apply']

/-- Exact reversal identity: `sumTauPos T τ k (T.symm^[k] ω) = sumTauNeg T τ k ω`. -/
lemma sumTauPos_symm_eq_sumTauNeg (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (k : ℕ) (ω : Ω) :
    sumTauPos T τ k (T.symm^[k] ω) = sumTauNeg T τ k ω := by
  induction k generalizing ω with
  | zero => simp [sumTauPos_zero, sumTauNeg_zero]
  | succ k ih =>
    rw [sumTauNeg_succ]
    have h1 : sumTauPos T τ (k + 1) (T.symm^[k + 1] ω) =
        τ (T.symm^[k + 1] ω) + sumTauPos T τ k (T (T.symm^[k + 1] ω)) := by
      unfold sumTauPos birkhoffSum
      rw [Finset.sum_range_succ']
      simp [Function.iterate_succ_apply, add_comm]
    have hcancel : T (T.symm^[k + 1] ω) = T.symm^[k] ω := by
      rw [Function.iterate_succ_apply', T.apply_symm_apply]
    rw [h1, hcancel, ih ω]
    ring

/-- The `k`-th forward slice of `underGraph τ` for time advance `t ≥ 0`. -/
def suspSlicePos (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (t : ℝ) (k : ℕ) : Set (Ω × ℝ) :=
  {p | p ∈ underGraph τ ∧ sumTauPos T τ k p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τ (k + 1) p.1}

/-- The `k`-th backward slice of `underGraph τ` (the exact image of `suspSlicePos T τ t k`). -/
def suspSliceImg (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (t : ℝ) (k : ℕ) : Set (Ω × ℝ) :=
  {p | p ∈ underGraph τ ∧
    t - sumTauNeg T τ k p.1 ≤ p.2 ∧
    p.2 < t - sumTauNeg T τ k p.1 + τ (T.symm^[k] p.1)}

lemma sumTauPos_measurable (T : Ω ≃ᵐ Ω) {τ : Ω → ℝ} (hτ : Measurable τ) (k : ℕ) :
    Measurable (sumTauPos T τ k) := by
  unfold sumTauPos birkhoffSum
  exact Finset.measurable_sum (Finset.range k) (f := fun j ω => τ (T^[j] ω)) fun j _ =>
    hτ.comp (T.measurable.iterate j)

lemma sumTauNeg_measurable (T : Ω ≃ᵐ Ω) {τ : Ω → ℝ} (hτ : Measurable τ) (k : ℕ) :
    Measurable (sumTauNeg T τ k) := by
  unfold sumTauNeg birkhoffSum
  exact Finset.measurable_sum (Finset.range k) fun j _ =>
    (hτ.comp T.symm.measurable).comp (T.symm.measurable.iterate j)

lemma suspSlicePos_measurableSet (T : Ω ≃ᵐ Ω) {τ : Ω → ℝ} (hτ : Measurable τ) (t : ℝ) (k : ℕ) :
    MeasurableSet (suspSlicePos T τ t k) := by
  have h1 : MeasurableSet {p : Ω × ℝ | sumTauPos T τ k p.1 ≤ p.2 + t} :=
    measurableSet_le ((sumTauPos_measurable T hτ k).comp measurable_fst)
      (measurable_snd.add measurable_const)
  have h2 : MeasurableSet {p : Ω × ℝ | p.2 + t < sumTauPos T τ (k + 1) p.1} :=
    measurableSet_lt (measurable_snd.add measurable_const)
      ((sumTauPos_measurable T hτ (k + 1)).comp measurable_fst)
  exact (underGraph_measurableSet hτ).inter (h1.inter h2)

lemma suspSliceImg_measurableSet (T : Ω ≃ᵐ Ω) {τ : Ω → ℝ} (hτ : Measurable τ) (t : ℝ) (k : ℕ) :
    MeasurableSet (suspSliceImg T τ t k) := by
  have h1 : MeasurableSet {p : Ω × ℝ | t - sumTauNeg T τ k p.1 ≤ p.2} :=
    measurableSet_le (measurable_const.sub ((sumTauNeg_measurable T hτ k).comp measurable_fst))
      measurable_snd
  have h2 : MeasurableSet {p : Ω × ℝ | p.2 < t - sumTauNeg T τ k p.1 + τ (T.symm^[k] p.1)} :=
    measurableSet_lt measurable_snd
      ((measurable_const.sub ((sumTauNeg_measurable T hτ k).comp measurable_fst)).add
        ((hτ.comp (T.symm.measurable.iterate k)).comp measurable_fst))
  exact (underGraph_measurableSet hτ).inter (h1.inter h2)

/-- The `k`-th branch map of the suspension flow. -/
def suspBranch (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (t : ℝ) (k : ℕ) (p : Ω × ℝ) : Ω × ℝ :=
  (T^[k] p.1, p.2 + t - sumTauPos T τ k p.1)

/-- The forward suspension flow `suspFlowPos T τ t` for `t ≥ 0`. -/
def suspFlowPos (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (t : ℝ) (p : Ω × ℝ) : Ω × ℝ :=
  @dite _ (∃ k : ℕ, sumTauPos T τ k p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τ (k + 1) p.1)
    (Classical.propDecidable _)
    (fun h => suspBranch T τ t (Classical.choose h) p)
    (fun _ => p)

lemma suspFlowPos_eq_branch (T : Ω ≃ᵐ Ω) {τ : Ω → ℝ} (hτ_pos : ∀ ω, 0 ≤ τ ω)
    (t : ℝ) {p : Ω × ℝ} {k : ℕ}
    (hk1 : sumTauPos T τ k p.1 ≤ p.2 + t) (hk2 : p.2 + t < sumTauPos T τ (k + 1) p.1) :
    suspFlowPos T τ t p = suspBranch T τ t k p := by
  have hmono : ∀ a b : ℕ, a ≤ b → sumTauPos T τ a p.1 ≤ sumTauPos T τ b p.1 := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => rw [sumTauPos_succ]; linarith [hτ_pos (T^[m] p.1)]
  have hex : ∃ j : ℕ, sumTauPos T τ j p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τ (j + 1) p.1 :=
    ⟨k, hk1, hk2⟩
  unfold suspFlowPos
  by_cases h : ∃ j : ℕ, sumTauPos T τ j p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τ (j + 1) p.1
  · rw [dite_eq_left h]
    have hch : Classical.choose h = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hmono (Classical.choose h + 1) k hlt, (Classical.choose_spec h).2, hk1]
      · linarith [hmono (k + 1) (Classical.choose h) hgt, hk2, (Classical.choose_spec h).1]
    rw [hch]
  · exact absurd hex h

lemma suspFlowPos_eq_self (T : Ω ≃ᵐ Ω) (τ : Ω → ℝ) (t : ℝ) {p : Ω × ℝ}
    (hnot : ¬ ∃ k : ℕ, sumTauPos T τ k p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τ (k + 1) p.1) :
    suspFlowPos T τ t p = p := by
  unfold suspFlowPos
  exact dite_eq_right hnot

lemma suspSlicePos_disjoint (T : Ω ≃ᵐ Ω) {τ : Ω → ℝ} (hτ_pos : ∀ ω, 0 < τ ω) (t : ℝ)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (suspSlicePos T τ t i) (suspSlicePos T τ t j) := by
  rw [Set.disjoint_left]
  intro p hi hj
  have hmono : ∀ a b : ℕ, a ≤ b → sumTauPos T τ a p.1 ≤ sumTauPos T τ b p.1 := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => rw [sumTauPos_succ]; linarith [hτ_pos (T^[m] p.1)]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hmono (i + 1) j hlt, hi.2.2, hj.2.1]
  · linarith [hmono (j + 1) i hgt, hj.2.2, hi.2.1]

lemma suspSliceImg_disjoint (T : Ω ≃ᵐ Ω) {τ : Ω → ℝ} (hτ_pos : ∀ ω, 0 < τ ω) (t : ℝ)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (suspSliceImg T τ t i) (suspSliceImg T τ t j) := by
  rw [Set.disjoint_left]
  intro p hi hj
  have hupper_eq : ∀ k : ℕ,
      t - sumTauNeg T τ (k + 1) p.1 + τ (T.symm^[k + 1] p.1) = t - sumTauNeg T τ k p.1 := by
    intro k; rw [sumTauNeg_succ]; ring
  have hmono : ∀ a b : ℕ, a ≤ b → t - sumTauNeg T τ b p.1 ≤ t - sumTauNeg T τ a p.1 := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => rw [sumTauNeg_succ]; linarith [hτ_pos (T.symm^[m + 1] p.1)]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : t - sumTauNeg T τ j p.1 + τ (T.symm^[j] p.1) ≤ t - sumTauNeg T τ i p.1 := by
      cases j with
      | zero => omega
      | succ j' => rw [hupper_eq j']; exact hmono i j' (by omega)
    linarith [hi.2.1, hj.2.2]
  · have hle : t - sumTauNeg T τ i p.1 + τ (T.symm^[i] p.1) ≤ t - sumTauNeg T τ j p.1 := by
      cases i with
      | zero => omega
      | succ i' => rw [hupper_eq i']; exact hmono j i' (by omega)
    linarith [hj.2.1, hi.2.2]

lemma suspFlowPos_measurable (T : Ω ≃ᵐ Ω) {τ : Ω → ℝ} (hτ : Measurable τ)
    (hτ_pos : ∀ ω, 0 ≤ τ ω) (t : ℝ) :
    Measurable (suspFlowPos T τ t) := by
  let E : ℕ → Set (Ω × ℝ) := fun k =>
    {p | sumTauPos T τ k p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τ (k + 1) p.1}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k =>
    (measurableSet_le ((sumTauPos_measurable T hτ k).comp measurable_fst)
      (measurable_snd.add measurable_const)).inter
    (measurableSet_lt (measurable_snd.add measurable_const)
      ((sumTauPos_measurable T hτ (k + 1)).comp measurable_fst))
  have hE_disj : ∀ {i j : ℕ}, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hi hj
    have hmono : ∀ a b : ℕ, a ≤ b → sumTauPos T τ a p.1 ≤ sumTauPos T τ b p.1 := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step m _ ih => rw [sumTauPos_succ]; linarith [hτ_pos (T^[m] p.1)]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hmono (i + 1) j hlt, hi.2, hj.1]
    · linarith [hmono (j + 1) i hgt, hj.2, hi.1]
  have hbr_meas : ∀ k : ℕ, Measurable (suspBranch T τ t k) := fun k =>
    ((T.measurable.iterate k).comp measurable_fst).prodMk
      ((measurable_snd.add measurable_const).sub ((sumTauPos_measurable T hτ k).comp measurable_fst))
  intro A hA
  have hpre : suspFlowPos T τ t ⁻¹' A =
      (⋃ k : ℕ, E k ∩ suspBranch T τ t k ⁻¹' A) ∪ ((⋃ k : ℕ, E k)ᶜ ∩ A) := by
    ext p
    by_cases hex : ∃ k : ℕ, p ∈ E k
    · obtain ⟨k, hk⟩ := hex
      have hflow : suspFlowPos T τ t p = suspBranch T τ t k p :=
        suspFlowPos_eq_branch T hτ_pos t hk.1 hk.2
      simp only [mem_preimage, hflow, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      constructor
      · intro h; left; exact ⟨k, hk, h⟩
      · rintro (⟨j, hj, h⟩ | ⟨hnot, _⟩)
        · have : j = k := by
            by_contra hne; exact Set.disjoint_left.mp (hE_disj hne) hj hk
          rwa [this] at h
        · exact absurd ⟨k, hk⟩ hnot
    · have hflow : suspFlowPos T τ t p = p :=
        suspFlowPos_eq_self T τ t hex
      simp only [mem_preimage, hflow, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      constructor
      · intro h; right; exact ⟨hex, h⟩
      · rintro (⟨j, hj, _⟩ | ⟨_, h⟩)
        · exact absurd ⟨j, hj⟩ hex
        · exact h
  rw [hpre]
  exact (MeasurableSet.iUnion fun k => (hE_meas k).inter (hbr_meas k hA)).union
    ((MeasurableSet.iUnion hE_meas).compl.inter hA)

/-- Each forward slice matches its exact image slice under `μ.prod volume`. -/
lemma prod_measure_suspSlicePos_eq_img (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    {τ : Ω → ℝ} (hτ_meas : Measurable τ) (t : ℝ) (k : ℕ)
    {A : Set (Ω × ℝ)} (hA : MeasurableSet A) :
    (μ.prod volume) (suspSlicePos T τ t k ∩ suspBranch T τ t k ⁻¹' A) =
      (μ.prod volume) (suspSliceImg T τ t k ∩ A) := by
  have hS1 : MeasurableSet (suspSlicePos T τ t k ∩ suspBranch T τ t k ⁻¹' A) :=
    (suspSlicePos_measurableSet T hτ_meas t k).inter
      ((((T.measurable.iterate k).comp measurable_fst).prodMk
        ((measurable_snd.add measurable_const).sub ((sumTauPos_measurable T hτ_meas k).comp measurable_fst))) hA)
  have hS2 : MeasurableSet (suspSliceImg T τ t k ∩ A) :=
    (suspSliceImg_measurableSet T hτ_meas t k).inter hA
  rw [Measure.prod_apply hS1, Measure.prod_apply hS2]
  have hfib : ∀ ω : Ω,
      volume (Prod.mk ω ⁻¹' (suspSlicePos T τ t k ∩ suspBranch T τ t k ⁻¹' A)) =
        volume (Prod.mk (T^[k] ω) ⁻¹' (suspSliceImg T τ t k ∩ A)) := by
    intro ω
    let shift : ℝ := t - sumTauPos T τ k ω
    have hpre : (fun s : ℝ => s + shift) ⁻¹' (Prod.mk (T^[k] ω) ⁻¹' (suspSliceImg T τ t k ∩ A)) =
        Prod.mk ω ⁻¹' (suspSlicePos T τ t k ∩ suspBranch T τ t k ⁻¹' A) := by
      ext s
      have hsymm_id : T.symm^[k] (T^[k] ω) = ω := by
        have hgen : ∀ m : ℕ, ∀ w : Ω, T.symm^[m] (T^[m] w) = w := by
          intro m
          induction m with
          | zero => intro w; rfl
          | succ m ih =>
            intro w
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
              T.symm_apply_apply, ih w]
        exact hgen k ω
      have hsum_id : sumTauNeg T τ k (T^[k] ω) = sumTauPos T τ k ω := by
        have := sumTauPos_symm_eq_sumTauNeg T τ k (T^[k] ω)
        rw [hsymm_id] at this
        exact this.symm
      simp only [mem_preimage, mem_inter_iff, suspSlicePos, suspSliceImg, suspBranch,
        underGraph, mem_setOf_eq, shift, hsymm_id, hsum_id, sumTauPos_succ]
      constructor
      · rintro ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩
        refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
        convert h4 using 2; ring
      · rintro ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩
        refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
        convert h4 using 2; ring
    rw [← hpre, (measurePreserving_add_right volume shift).measure_preimage_emb
      (measurableEmbedding_addRight shift)]
  simp_rw [hfib]
  have hmeas_g : Measurable (fun ω' : Ω => volume (Prod.mk ω' ⁻¹' (suspSliceImg T τ t k ∩ A))) :=
    measurable_measure_prodMk_left hS2
  exact (hT.iterate k).lintegral_comp hmeas_g

/-- The forward suspension flow `suspFlowPos T τ t` preserves the Palm probability measure
`suspMeasure μ τ` for every `t ≥ 0`. -/
theorem suspFlowPos_measurePreserving (T : Ω ≃ᵐ Ω) (hT : Ergodic T μ)
    {τ : Ω → ℝ} (hτ_meas : Measurable τ) (hτ_int : Integrable τ μ)
    (hτ_pos : ∀ ω, 0 < τ ω) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (suspFlowPos T τ t) (suspMeasure μ τ) (suspMeasure μ τ) := by
  have hτ_mean_pos : 0 < ∫ ω, τ ω ∂μ := by
    have hnn : 0 ≤ ∫ ω, τ ω ∂μ := integral_nonneg fun ω => le_of_lt (hτ_pos ω)
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => le_of_lt (hτ_pos ω))
        hτ_int).mp h0.symm
      have hf : ∀ᵐ _ : Ω ∂μ, False := by
        filter_upwards [hae] with ω hω; exact ne_of_gt (hτ_pos ω) hω
      have : μ univ = 0 := by simp [ae_iff] at hf
      simp [measure_univ] at this
    · exact hpos
  have hf_meas : Measurable (suspFlowPos T τ t) :=
    suspFlowPos_measurable T hτ_meas (fun ω => le_of_lt (hτ_pos ω)) t
  refine ⟨hf_meas, ?_⟩
  ext A hA
  rw [Measure.map_apply hf_meas hA]
  unfold suspMeasure
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply (hf_meas hA), Measure.restrict_apply hA]
  congr 1
  have hSpos_top : ∀ᵐ ω ∂μ, Tendsto (fun k => sumTauPos T τ k ω) atTop atTop :=
    ergodic_birkhoffSum_tendsto_atTop hT hτ_meas hτ_int hτ_mean_pos
  have hT_symm : Ergodic T.symm μ := ergodic_symm hT
  have hSneg_top : ∀ᵐ ω ∂μ, Tendsto (fun k => sumTauNeg T τ k ω) atTop atTop := by
    have hτ'_meas : Measurable (fun w => τ (T.symm w)) := hτ_meas.comp T.symm.measurable
    have hτ'_int : Integrable (fun w => τ (T.symm w)) μ :=
      hT_symm.toMeasurePreserving.integrable_comp_of_integrable hτ_int
    have hτ'_pos : 0 < ∫ ω, τ (T.symm ω) ∂μ := by
      rw [hT_symm.toMeasurePreserving.integral_comp' τ]; exact hτ_mean_pos
    exact ergodic_birkhoffSum_tendsto_atTop hT_symm hτ'_meas hτ'_int hτ'_pos
  have hcov_pos : (⋃ k : ℕ, suspSlicePos T τ t k) =ᵐ[μ.prod volume] underGraph τ := by
    have hsub : (⋃ k : ℕ, suspSlicePos T τ t k) ⊆ underGraph τ :=
      iUnion_subset fun _ _ hp => hp.1
    have hdiff_m : MeasurableSet (underGraph τ \ ⋃ k : ℕ, suspSlicePos T τ t k) :=
      (underGraph_measurableSet hτ_meas).diff
        (MeasurableSet.iUnion fun k => suspSlicePos_measurableSet T hτ_meas t k)
    have hdiff_null : (μ.prod volume) (underGraph τ \ ⋃ k : ℕ, suspSlicePos T τ t k) = 0 := by
      rw [Measure.prod_apply hdiff_m]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiff_m)).mpr ?_
      filter_upwards [hSpos_top] with ω hω
      have hempty : Prod.mk ω ⁻¹' (underGraph τ \ ⋃ k : ℕ, suspSlicePos T τ t k) = ∅ := by
        ext s
        simp only [mem_preimage, mem_diff, mem_empty_iff_false, iff_false, not_and, not_not]
        intro hs
        have hst_nn : 0 ≤ s + t := by linarith [hs.1]
        have hex : ∃ n : ℕ, s + t < sumTauPos T τ n ω :=
          (hω.eventually (eventually_gt_atTop (s + t))).exists
        let m : ℕ := Nat.find hex
        have hm_gt : s + t < sumTauPos T τ m ω := Nat.find_spec hex
        have hm_pos : 0 < m := by
          by_contra hm0; push Not at hm0
          have : m = 0 := by omega
          rw [this, sumTauPos_zero] at hm_gt; linarith
        let k : ℕ := m - 1
        have hk_succ : k + 1 = m := by omega
        have hk_le : sumTauPos T τ k ω ≤ s + t := by
          by_contra hgt; push Not at hgt
          exact Nat.find_min hex (by omega : k < m) hgt
        exact mem_iUnion.mpr ⟨k, hs, hk_le, hk_succ ▸ hm_gt⟩
      simp [hempty]
    exact ae_eq_set.mpr ⟨by simp [Set.diff_eq_empty.mpr hsub], hdiff_null⟩
  have hcov_img : (⋃ k : ℕ, suspSliceImg T τ t k) =ᵐ[μ.prod volume] underGraph τ := by
    have hsub : (⋃ k : ℕ, suspSliceImg T τ t k) ⊆ underGraph τ :=
      iUnion_subset fun _ _ hp => hp.1
    have hdiff_m : MeasurableSet (underGraph τ \ ⋃ k : ℕ, suspSliceImg T τ t k) :=
      (underGraph_measurableSet hτ_meas).diff
        (MeasurableSet.iUnion fun k => suspSliceImg_measurableSet T hτ_meas t k)
    have hdiff_null : (μ.prod volume) (underGraph τ \ ⋃ k : ℕ, suspSliceImg T τ t k) = 0 := by
      rw [Measure.prod_apply hdiff_m]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiff_m)).mpr ?_
      filter_upwards [hSneg_top] with ω hω
      have hempty : Prod.mk ω ⁻¹' (underGraph τ \ ⋃ k : ℕ, suspSliceImg T τ t k) = ∅ := by
        ext s
        simp only [mem_preimage, mem_diff, mem_empty_iff_false, iff_false, not_and, not_not]
        intro hs
        have hex : ∃ n : ℕ, t - s ≤ sumTauNeg T τ n ω :=
          (hω.eventually (eventually_ge_atTop (t - s))).exists
        have hk_ge : t - s ≤ sumTauNeg T τ (Nat.find hex) ω := Nat.find_spec hex
        refine mem_iUnion.mpr ⟨Nat.find hex, hs, by linarith, ?_⟩
        cases hk_eq : Nat.find hex with
        | zero =>
          simp only [sumTauNeg_zero, Function.iterate_zero, id_eq, sub_zero]
          linarith [hs.2]
        | succ k' =>
          have hlt : sumTauNeg T τ k' ω < t - s := by
            by_contra hge; push Not at hge
            exact Nat.find_min hex (by omega : k' < Nat.find hex) hge
          have hrew : t - sumTauNeg T τ (k' + 1) ω + τ (T.symm^[k' + 1] ω) =
              t - sumTauNeg T τ k' ω := by
            rw [sumTauNeg_succ]; ring
          linarith
      simp [hempty]
    exact ae_eq_set.mpr ⟨by simp [Set.diff_eq_empty.mpr hsub], hdiff_null⟩
  have hlhs_eq : (μ.prod volume) (suspFlowPos T τ t ⁻¹' A ∩ underGraph τ) =
      ∑' k : ℕ, (μ.prod volume) (suspSlicePos T τ t k ∩ suspBranch T τ t k ⁻¹' A) := by
    have hae : (suspFlowPos T τ t ⁻¹' A ∩ underGraph τ) =ᵐ[μ.prod volume]
        ⋃ k : ℕ, (suspSlicePos T τ t k ∩ suspBranch T τ t k ⁻¹' A) := by
      have h1 : (suspFlowPos T τ t ⁻¹' A ∩ underGraph τ) =ᵐ[μ.prod volume]
          (suspFlowPos T τ t ⁻¹' A ∩ ⋃ k : ℕ, suspSlicePos T τ t k) :=
        Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl hcov_pos.symm
      refine h1.trans (Filter.EventuallyEqSet.of_eq ?_)
      ext p
      simp only [mem_inter_iff, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨hA_p, k, hk⟩
        have hflow : suspFlowPos T τ t p = suspBranch T τ t k p :=
          suspFlowPos_eq_branch T (fun ω => le_of_lt (hτ_pos ω)) t hk.2.1 hk.2.2
        rw [hflow] at hA_p
        exact ⟨k, hk, hA_p⟩
      · rintro ⟨k, hk, hA_p⟩
        have hflow : suspFlowPos T τ t p = suspBranch T τ t k p :=
          suspFlowPos_eq_branch T (fun ω => le_of_lt (hτ_pos ω)) t hk.2.1 hk.2.2
        exact ⟨hflow ▸ hA_p, k, hk⟩
    rw [measure_congr hae, measure_iUnion]
    · intro i j hij
      exact (suspSlicePos_disjoint T hτ_pos t hij).mono inter_subset_left inter_subset_left
    · intro k
      exact (suspSlicePos_measurableSet T hτ_meas t k).inter
        ((((T.measurable.iterate k).comp measurable_fst).prodMk
          ((measurable_snd.add measurable_const).sub
            ((sumTauPos_measurable T hτ_meas k).comp measurable_fst))) hA)
  have hrhs_eq : (μ.prod volume) (A ∩ underGraph τ) =
      ∑' k : ℕ, (μ.prod volume) (suspSliceImg T τ t k ∩ A) := by
    have hae : (A ∩ underGraph τ) =ᵐ[μ.prod volume]
        ⋃ k : ℕ, (suspSliceImg T τ t k ∩ A) := by
      have h1 : (A ∩ underGraph τ) =ᵐ[μ.prod volume]
          (A ∩ ⋃ k : ℕ, suspSliceImg T τ t k) :=
        Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl hcov_img.symm
      refine h1.trans (Filter.EventuallyEqSet.of_eq ?_)
      ext p; simp [and_comm]
    rw [measure_congr hae, measure_iUnion]
    · intro i j hij
      exact (suspSliceImg_disjoint T hτ_pos t hij).mono inter_subset_left inter_subset_left
    · intro k
      exact (suspSliceImg_measurableSet T hτ_meas t k).inter hA
  rw [hlhs_eq, hrhs_eq]
  congr 1; funext k
  exact prod_measure_suspSlicePos_eq_img T hT.toMeasurePreserving hτ_meas t k hA

/-- Helper: if `X_n → 0` a.s., then `μ {ω | ε < X_n ω} → 0`. -/
lemma tendsto_measure_gt_of_ae_tendsto_zero {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_lim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ε < X n ω}) atTop (𝓝 0) := by
  let S : ℕ → Set Ω := fun n => {ω | ε < X n ω}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n => hX_meas n measurableSet_Ioi
  have hlim_ind : ∀ᵐ ω ∂μ, Tendsto (fun n => (S n).indicator (fun _ => (1 : ℝ)) ω) atTop (𝓝 0) := by
    filter_upwards [hX_lim] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (Iio_mem_nhds hε)] with n hn
    have hnot : ω ∉ S n := by dsimp [S]; exact not_lt.mpr (le_of_lt hn)
    simp [Set.indicator_of_notMem hnot]
  have hbd : ∀ n, ∀ᵐ ω ∂μ, ‖(S n).indicator (fun _ => (1 : ℝ)) ω‖ ≤ 1 := fun n =>
    ae_of_all _ fun ω => by
      by_cases h : ω ∈ S n
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
  have hdom := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    (fun n => aestronglyMeasurable_const.indicator (hS_meas n))
    (integrable_const (1 : ℝ)) hbd hlim_ind
  have hreal : Tendsto (fun n => μ.real (S n)) atTop (𝓝 0) := by
    have hdom' : Tendsto (fun n => ∫ ω, (S n).indicator (fun _ => (1 : ℝ)) ω ∂μ) atTop (𝓝 0) := by
      simpa using hdom
    refine hdom'.congr fun n => ?_
    rw [integral_indicator (hS_meas n), setIntegral_const, smul_eq_mul, mul_one]
  have heq : (fun n => μ (S n)) = (fun n => ENNReal.ofReal (μ.real (S n))) := by
    funext n; exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  rw [heq]
  have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  simpa [Function.comp_def] using hcomp

/-- Almost-sure convergence of the `eq18_telescoping` remainder to `0` and exact
representation `u(ω, s) = c + ∑' k : ℕ, exp(-a * (s + sumTauNeg T τ k ω))` a.s.
under `μ` (and hence under `suspMeasure μ τ`). -/
theorem eq18_series_ae {a c : ℝ} (ha : 0 < a)
    (T : Ω ≃ᵐ Ω) (hT : Ergodic T μ)
    {uStar τ : Ω → ℝ}
    (hu_meas : Measurable uStar) (hu_ge : ∀ ω, c ≤ uStar ω)
    (hτ_meas : Measurable τ) (hτ_int : Integrable τ μ) (hτ_pos : ∀ ω, 0 < τ ω)
    (hjump : ∀ ω, uStar (T ω) = c + (uStar ω - c) * Real.exp (-a * τ ω) + 1) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun n : ℕ =>
        c + ∑ k ∈ Finset.range n, Real.exp (-a * (s + sumTauNeg T τ k ω)))
        atTop (𝓝 (c + (uStar ω - c) * Real.exp (-a * s))) := by
  have hτ_mean_pos : 0 < ∫ ω, τ ω ∂μ := by
    have hnn : 0 ≤ ∫ ω, τ ω ∂μ := integral_nonneg fun ω => le_of_lt (hτ_pos ω)
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => le_of_lt (hτ_pos ω))
        hτ_int).mp h0.symm
      have hf : ∀ᵐ _ : Ω ∂μ, False := by
        filter_upwards [hae] with ω hω; exact ne_of_gt (hτ_pos ω) hω
      have : μ univ = 0 := by simp [ae_iff] at hf
      simp [measure_univ] at this
    · exact hpos
  have hT_symm : Ergodic T.symm μ := ergodic_symm hT
  have hSneg_top : ∀ᵐ ω ∂μ, Tendsto (fun k => sumTauNeg T τ k ω) atTop atTop := by
    have hτ'_meas : Measurable (fun w => τ (T.symm w)) := hτ_meas.comp T.symm.measurable
    have hτ'_int : Integrable (fun w => τ (T.symm w)) μ :=
      hT_symm.toMeasurePreserving.integrable_comp_of_integrable hτ_int
    have hτ'_pos : 0 < ∫ ω, τ (T.symm ω) ∂μ := by
      rw [hT_symm.toMeasurePreserving.integral_comp' τ]; exact hτ_mean_pos
    exact ergodic_birkhoffSum_tendsto_atTop hT_symm hτ'_meas hτ'_int hτ'_pos
  let R : ℕ → Ω → ℝ := fun n ω => (uStar (T.symm^[n] ω) - c) * Real.exp (-a * sumTauNeg T τ n ω)
  have htel : ∀ ω (n : ℕ),
      (uStar ω - c) - ∑ k ∈ Finset.range n, Real.exp (-a * sumTauNeg T τ k ω) = R n ω := by
    intro ω n
    induction n with
    | zero => simp [R, sumTauNeg_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hj := hjump (T.symm^[n + 1] ω)
      have hcancel : T (T.symm^[n + 1] ω) = T.symm^[n] ω := by
        rw [Function.iterate_succ_apply', T.apply_symm_apply]
      rw [hcancel] at hj
      have hstep : R n ω - Real.exp (-a * sumTauNeg T τ n ω) = R (n + 1) ω := by
        dsimp [R]
        rw [hj, sumTauNeg_succ]
        have hrew : (c + (uStar (T.symm^[n + 1] ω) - c) *
              Real.exp (-a * τ (T.symm^[n + 1] ω)) + 1 - c) =
            (uStar (T.symm^[n + 1] ω) - c) *
              Real.exp (-a * τ (T.symm^[n + 1] ω)) + 1 := by ring
        rw [hrew, add_mul, one_mul, mul_assoc, ← Real.exp_add]
        have hexp : -a * τ (T.symm^[n + 1] ω) + -a * sumTauNeg T τ n ω =
            -a * (sumTauNeg T τ n ω + τ (T.symm^[n + 1] ω)) := by ring
        rw [hexp]
        have hiter : T.symm^[n] (T.symm ω) = T.symm^[n + 1] ω := (Function.iterate_succ_apply T.symm n ω).symm
        rw [hiter]; ring
      linarith
  have hpick : ∀ j : ℕ, ∃ n : ℕ, μ {ω | (1 / 2 : ℝ) ^ j < R n ω} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
    intro j
    have hε : 0 < (1 / 2 : ℝ) ^ j := by positivity
    have htail_u : Tendsto (fun M : ℕ => μ {ω | (M : ℝ) < uStar ω - c}) atTop (𝓝 0) := by
      let U : ℕ → Set Ω := fun M => {ω | (M : ℝ) < uStar ω - c}
      have hanti : Antitone U := fun m n hmn ω hω => by
        dsimp [U] at hω ⊢
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        linarith
      have hinter : (⋂ M : ℕ, U M) = ∅ := by
        ext ω
        simp only [mem_iInter, U, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
        exact exists_nat_ge (uStar ω - c)
      have h := tendsto_measure_iInter_atTop (μ := μ) (s := U)
        (fun M => (measurableSet_lt measurable_const (hu_meas.sub measurable_const)).nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ (U 0)⟩
      rw [hinter, measure_empty] at h
      exact h
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
    obtain ⟨M, hM⟩ := (htail_u.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hhalf_pos))).exists
    have htail_S : Tendsto (fun n : ℕ =>
        μ {ω | (1 / 2 : ℝ) ^ j < (M : ℝ) * Real.exp (-a * sumTauNeg T τ n ω)}) atTop (𝓝 0) := by
      have hX_meas : ∀ n : ℕ, Measurable (fun ω => (M : ℝ) * Real.exp (-a * sumTauNeg T τ n ω)) :=
        fun n => measurable_const.mul (Real.continuous_exp.measurable.comp
          ((sumTauNeg_measurable T hτ_meas n).const_mul (-a)))
      have hX_lim : ∀ᵐ ω ∂μ, Tendsto (fun n => (M : ℝ) * Real.exp (-a * sumTauNeg T τ n ω)) atTop (𝓝 0) := by
        filter_upwards [hSneg_top] with ω hω
        have h1 : Tendsto (fun n => -a * sumTauNeg T τ n ω) atTop atBot :=
          hω.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
        have h2 : Tendsto (fun n => Real.exp (-a * sumTauNeg T τ n ω)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp h1
        have h3 := h2.const_mul (M : ℝ)
        rw [mul_zero] at h3
        exact h3
      exact tendsto_measure_gt_of_ae_tendsto_zero (X := fun n ω => (M : ℝ) * Real.exp (-a * sumTauNeg T τ n ω))
        hX_meas hX_lim hε
    obtain ⟨n, hn⟩ := (htail_S.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hhalf_pos))).exists
    refine ⟨n, ?_⟩
    have hsub : {ω | (1 / 2 : ℝ) ^ j < R n ω} ⊆
        {ω | (M : ℝ) < uStar (T.symm^[n] ω) - c} ∪
        {ω | (1 / 2 : ℝ) ^ j < (M : ℝ) * Real.exp (-a * sumTauNeg T τ n ω)} := by
      intro ω hω
      by_cases h1 : (M : ℝ) < uStar (T.symm^[n] ω) - c
      · exact Or.inl h1
      · right; push Not at h1
        exact lt_of_lt_of_le hω (mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _)))
    have hstat : μ {ω | (M : ℝ) < uStar (T.symm^[n] ω) - c} = μ {ω | (M : ℝ) < uStar ω - c} :=
      (hT_symm.toMeasurePreserving.iterate n).measure_preimage
        (s := {ω | (M : ℝ) < uStar ω - c})
        (measurableSet_lt (measurable_const (a := (M : ℝ)))
          (hu_meas.sub (measurable_const (a := c)))).nullMeasurableSet
    calc μ {ω | (1 / 2 : ℝ) ^ j < R n ω}
        ≤ μ {ω | (M : ℝ) < uStar (T.symm^[n] ω) - c} +
          μ {ω | (1 / 2 : ℝ) ^ j < (M : ℝ) * Real.exp (-a * sumTauNeg T τ n ω)} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ {ω | (M : ℝ) < uStar ω - c} +
          μ {ω | (1 / 2 : ℝ) ^ j < (M : ℝ) * Real.exp (-a * sumTauNeg T τ n ω)} := by rw [hstat]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) :=
          add_le_add (le_of_lt hM) (le_of_lt hn)
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  choose nseq hnseq using hpick
  have htsum_ne_top : ∑' j : ℕ, μ {ω | (1 / 2 : ℝ) ^ j < R (nseq j) ω} ≠ ⊤ := by
    have hle := tsum_le_tsum hnseq
    have hfin : ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  have hbc : ∀ᵐ ω ∂μ, ∀ᶠ j : ℕ in atTop, R (nseq j) ω ≤ (1 / 2 : ℝ) ^ j := by
    have h0 := measure_limsup_atTop_eq_zero htsum_ne_top
    have hae : ∀ᵐ ω ∂μ, ω ∉ limsup (fun j => {ω | (1 / 2 : ℝ) ^ j < R (nseq j) ω}) atTop := by
      rw [ae_iff]; simpa using h0
    filter_upwards [hae] with ω hω
    rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
    filter_upwards [hω] with j hj
    exact le_of_not_gt hj
  filter_upwards [hbc] with ω hω s _
  have hR_sub : Tendsto (fun j : ℕ => R (nseq j) ω) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun j =>
        mul_nonneg (sub_nonneg.mpr (hu_ge _)) (le_of_lt (Real.exp_pos _)))
      hω (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  let P : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, Real.exp (-a * sumTauNeg T τ k ω)
  have hP_mono : Monotone P := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
      fun _ _ _ => le_of_lt (Real.exp_pos _)
  have hP_le : ∀ n : ℕ, P n ≤ uStar ω - c := fun n => by
    have hRnn : 0 ≤ R n ω := mul_nonneg (sub_nonneg.mpr (hu_ge _)) (le_of_lt (Real.exp_pos _))
    linarith [htel ω n]
  have hP_bdd : BddAbove (range P) := ⟨uStar ω - c, by rintro _ ⟨n, rfl⟩; exact hP_le n⟩
  have hP_tend : Tendsto P atTop (𝓝 (⨆ n, P n)) := tendsto_atTop_ciSup hP_mono hP_bdd
  have hsup_ge : uStar ω - c ≤ ⨆ n, P n := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, hj⟩ := (hR_sub.eventually (Iio_mem_nhds hε)).exists
    have h1 : uStar ω - c - ε < P (nseq j) := by linarith [htel ω (nseq j)]
    have h2 : P (nseq j) ≤ ⨆ n, P n := le_ciSup hP_bdd (nseq j)
    linarith
  have hsup_eq : ⨆ n, P n = uStar ω - c :=
    le_antisymm (ciSup_le hP_le) hsup_ge
  rw [hsup_eq] at hP_tend
  have heq_fn : (fun n : ℕ => c + ∑ k ∈ Finset.range n, Real.exp (-a * (s + sumTauNeg T τ k ω))) =
      (fun n : ℕ => c + P n * Real.exp (-a * s)) := by
    funext n
    congr 1
    dsimp [P]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [heq_fn]
  exact tendsto_const_nhds.add (hP_tend.mul_const (Real.exp (-a * s)))

/-- Time-change form of the intensity of eq. (18): the integral of
`λ(t) = u(t) * b(X(t))` over `[T_k, T_{k+1}]` equals the `k`-th exponential mark `E₀(T^k ω)`. -/
theorem eq18_intensity_time_change {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (T : Ω ≃ᵐ Ω) {b₀ E₀ uStar : Ω → ℝ}
    (hb_pos : ∀ ω, 0 < b₀ ω) (hu_ge : ∀ ω, c ≤ uStar ω) (hE_nn : ∀ ω, 0 ≤ E₀ ω)
    (k : ℕ) (ω : Ω) :
    cumInt a c (b₀ (T^[k] ω)) (uStar (T^[k] ω))
      (tau a c ha hc (b₀ (T^[k] ω)) (uStar (T^[k] ω)) (E₀ (T^[k] ω))) = E₀ (T^[k] ω) :=
  cumInt_tau ha hc (hb_pos _) (hu_ge _) (hE_nn _)

end SuspensionFlow

#print axioms suspFlowPos_measurePreserving
#print axioms eq18_series_ae
#print axioms eq18_intensity_time_change
#print axioms sumTauPos_symm_eq_sumTauNeg


/-! ## Step 4b(B): Ergodicity of the two-sided i.i.d. shift and Section 5.3.1

In this section we formalize the concrete stochastic process of Sancetta (2018),
Section 5.3.1:
- One probability space `Ω_iid = ℤ → ℝ × ℝ` carrying the two-sided i.i.d. product measure
  `ν = Measure.infinitePi (fun _ : ℤ => μ_ε.prod (ProbabilityTheory.expMeasure 1))`,
  where `μ_ε` is any probability measure on `ℝ` of bounded support and `expMeasure 1` is `Exp(1)`.
- The bilateral shift `shiftEquiv : (ℤ → α) ≃ᵐ (ℤ → α)`, `(shiftEquiv ω) i = ω (i + 1)`.
- A self-contained proof that `shiftEquiv` is `MeasurePreserving` and `Ergodic` under
  `Measure.infinitePi (fun _ : ℤ => p)` for any probability measure `p` on any measurable space `α`
  (approximating an invariant set by a finite-coordinate cylinder, shifting far away, and using
  independence of disjoint coordinate blocks to obtain `ν A = (ν A)^2`).
- The 1-dimensional VAR(1) covariate `X₀ ω = ∑' k : ℕ, 0.95^k * clampR R (ω (-k)).1`
  (agreeing with the unclamped innovation a.s. when `∀ᵐ x ∂μ_ε, |x| ≤ R`; the `ℝ^K` case follows
  identically with continuous `g₀ : ℝ^K → ℝ`), and `b₀ ω = exp (g₀ (X₀ ω))` for continuous `g₀`.
- The waiting mark `E₀ ω = max 0 (ω 0).2` (equal to `(ω 0).2` a.s.), independent of the entire
  innovation/covariate sequence and of all past marks `E_j` (`j < 0`), hence independent of both
  `b₀` and the stationary solution `uStar`.
- Combined final theorems `section531_supercritical`, `section531_subcritical`, and concrete
  non-vacuity witness `section531_nonvacuous`.
-/

section Section531

open ProbabilityTheory MeasurableSpace

/-- The bilateral left shift `(shiftEquiv α ω) i = ω (i + 1)` on `ℤ → α`. -/
def shiftEquiv (α : Type*) [MeasurableSpace α] : (ℤ → α) ≃ᵐ (ℤ → α) :=
  MeasurableEquiv.piCongrLeft (fun _ : ℤ => α) (Equiv.subRight (1 : ℤ))

@[simp]
lemma shiftEquiv_apply {α : Type*} [MeasurableSpace α] (ω : ℤ → α) (i : ℤ) :
    shiftEquiv α ω i = ω (i + 1) := by
  simp [shiftEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, Equiv.subRight]

@[simp]
lemma shiftEquiv_iterate_apply {α : Type*} [MeasurableSpace α] (n : ℕ) (ω : ℤ → α) (i : ℤ) :
    (shiftEquiv α)^[n] ω i = ω (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shiftEquiv_apply, ih (i + 1)]
    congr 1; push_cast; ring

/-- The shift preserves the two-sided i.i.d. product measure `Measure.infinitePi`. -/
lemma shiftEquiv_measurePreserving {α : Type*} [MeasurableSpace α]
    (p : Measure α) [IsProbabilityMeasure p] :
    MeasurePreserving (shiftEquiv α)
      (Measure.infinitePi (fun _ : ℤ => p)) (Measure.infinitePi (fun _ : ℤ => p)) where
  measurable := (shiftEquiv α).measurable
  map_eq := by
    simpa [shiftEquiv] using
      Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => p) (Equiv.subRight (1 : ℤ))

/-- On `Measure.infinitePi`, measurable cylinders supported on disjoint finite sets of
coordinates are independent. -/
lemma infinitePi_cylinder_inter_eq_mul {α : Type*} [MeasurableSpace α]
    (p : Measure α) [IsProbabilityMeasure p]
    {s₁ s₂ : Finset ℤ} (hdisj : Disjoint s₁ s₂)
    {S₁ : Set (∀ _ : s₁, α)} (hS₁ : MeasurableSet S₁)
    {S₂ : Set (∀ _ : s₂, α)} (hS₂ : MeasurableSet S₂) :
    let ν := Measure.infinitePi (fun _ : ℤ => p)
    ν (cylinder s₁ S₁ ∩ cylinder s₂ S₂) = ν (cylinder s₁ S₁) * ν (cylinder s₂ S₂) := by
  intro ν
  have hcoord_indep : iIndepFun (fun (i : ℤ) (ω : ℤ → α) => ω i) ν :=
    iIndepFun_infinitePi (P := fun _ : ℤ => p) (X := fun _ x => x) (fun _ => measurable_id)
  have hcomap_indep : iIndep (fun i : ℤ => MeasurableSpace.comap (fun ω : ℤ → α => ω i) inferInstance) ν :=
    (iIndepFun_iff_iIndep _ _ _).mp hcoord_indep
  have hsup_indep : Indep
      (⨆ i ∈ (s₁ : Set ℤ), MeasurableSpace.comap (fun ω : ℤ → α => ω i) inferInstance)
      (⨆ i ∈ (s₂ : Set ℤ), MeasurableSpace.comap (fun ω : ℤ → α => ω i) inferInstance) ν :=
    indep_iSup_of_disjoint
      (fun i => (measurable_pi_apply i).comap_le)
      hcomap_indep
      (Finset.disjoint_coe.mpr hdisj)
  have hmeas_cyl : ∀ (s : Finset ℤ) {S : Set (∀ _ : s, α)}, MeasurableSet S →
      MeasurableSet[⨆ i ∈ (s : Set ℤ), MeasurableSpace.comap (fun ω : ℤ → α => ω i) inferInstance]
        (cylinder s S) := by
    intro s S hS
    let ms : MeasurableSpace (ℤ → α) :=
      ⨆ i ∈ (s : Set ℤ), MeasurableSpace.comap (fun ω : ℤ → α => ω i) inferInstance
    have hres : @Measurable (ℤ → α) (∀ _ : s, α) ms _ (s.restrict) := by
      rw [measurable_pi_iff]
      intro j
      have hle : MeasurableSpace.comap (fun ω : ℤ → α => ω j.1) inferInstance ≤ ms :=
        le_biSup (f := fun i => MeasurableSpace.comap (fun ω : ℤ → α => ω i) inferInstance) j.2
      exact (comap_measurable (fun ω : ℤ → α => ω j.1)).mono hle le_rfl
    exact hres hS
  simpa using hsup_indep _ _ (hmeas_cyl s₁ hS₁) (hmeas_cyl s₂ hS₂)

/-- Shifting a measurable cylinder backward by `n` steps yields a measurable cylinder
supported on the translated finite coordinate set `s.image (· + n)`. -/
lemma shiftEquiv_preimage_cylinder {α : Type*} [MeasurableSpace α]
    (n : ℕ) (s : Finset ℤ) {S : Set (∀ _ : s, α)} (hS : MeasurableSet S) :
    ∃ T : Set (∀ _ : s.image (· + (n : ℤ)), α),
      MeasurableSet T ∧
      ((shiftEquiv α)^[n]) ⁻¹' cylinder s S = cylinder (s.image (· + (n : ℤ))) T := by
  let f : (∀ _ : s.image (· + (n : ℤ)), α) → (∀ _ : s, α) :=
    fun y j => y ⟨j.1 + n, Finset.mem_image_of_mem (· + (n : ℤ)) j.2⟩
  refine ⟨f ⁻¹' S, ?_, ?_⟩
  · have hf : Measurable f := by
      rw [measurable_pi_iff]
      intro j
      exact measurable_pi_apply (⟨j.1 + n, Finset.mem_image_of_mem (· + (n : ℤ)) j.2⟩ :
        s.image (· + (n : ℤ)))
    exact hf hS
  · ext ω
    simp only [mem_preimage, cylinder, f, Finset.restrict_def, shiftEquiv_iterate_apply]

/-- The bilateral shift is ergodic under every two-sided i.i.d. product measure
`Measure.infinitePi (fun _ : ℤ => p)`. -/
theorem infinitePi_shift_ergodic {α : Type*} [MeasurableSpace α]
    (p : Measure α) [IsProbabilityMeasure p] :
    Ergodic (shiftEquiv α) (Measure.infinitePi (fun _ : ℤ => p)) := by
  let ν : Measure (ℤ → α) := Measure.infinitePi (fun _ : ℤ => p)
  have hmp : MeasurePreserving (shiftEquiv α) ν ν := shiftEquiv_measurePreserving p
  refine ⟨hmp, ⟨fun {A0} hA0_null hA0_inv => ?_⟩⟩
  -- Replace A0 by a genuinely measurable set A with A =ᵐ[ν] A0.
  let A : Set (ℤ → α) := toMeasurable ν A0
  have hA_meas : MeasurableSet A := measurableSet_toMeasurable ν A0
  have hA_ae : A =ᵐ[ν] A0 := ae_eq_set.mpr ⟨by
    have h1 : ν (toMeasurable ν A0) = ν A0 := measure_toMeasurable A0
    have heq := measure_diff (subset_toMeasurable ν A0) hA0_null (measure_ne_top ν A0)
    rw [h1, tsub_self] at heq; exact heq,
    by rw [Set.sdiff_eq_empty.mpr (subset_toMeasurable ν A0), measure_empty]⟩
  have hA_inv : (shiftEquiv α) ⁻¹' A =ᵐ[ν] A :=
    (hmp.quasiMeasurePreserving.preimage_ae_eq hA_ae).trans (hA0_inv.trans hA_ae.symm)
  have hinv_n : ∀ n : ℕ, ((shiftEquiv α)^[n]) ⁻¹' A =ᵐ[ν] A := by
    intro n
    induction n with
    | zero => exact Filter.EventuallyEqSet.rfl
    | succ n ih =>
      have h1 : ((shiftEquiv α)^[n + 1]) ⁻¹' A = (shiftEquiv α) ⁻¹' (((shiftEquiv α)^[n]) ⁻¹' A) := by
        ext ω; simp [Function.iterate_succ_apply]
      rw [h1]
      exact (hmp.quasiMeasurePreserving.preimage_ae_eq ih).trans hA_inv
  have hsq : ν.real A = ν.real A * ν.real A := by
    refine eq_of_abs_sub_eq_zero (le_antisymm ?_ (abs_nonneg _))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let δ : ℝ := min (ε / 4) 1
    have hδ_pos : 0 < δ := by positivity
    have hcov : ∃ D : Set (Set (ℤ → α)), D.Countable ∧ D ⊆ measurableCylinders (fun _ : ℤ => α) ∧
        ν (⋃₀ D)ᶜ = 0 := by
      refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact (mem_measurableCylinders _).mpr ⟨∅, Set.univ, MeasurableSet.univ, by simp [cylinder]⟩
    obtain ⟨C, hC_cyl, hAC⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := ν) (C := measurableCylinders (fun _ : ℤ => α))
      isSetRing_measurableCylinders hcov generateFrom_measurableCylinders.symm
      hA_meas (ENNReal.ofReal_pos.mpr hδ_pos)
    obtain ⟨s, S, hS_meas, rfl⟩ := (mem_measurableCylinders C).mp hC_cyl
    let Cset : Set (ℤ → α) := cylinder s S
    let n : ℕ := s.sup Int.natAbs * 2 + 1
    have hdisj : Disjoint s (s.image (· + (n : ℤ))) := by
      rw [Finset.disjoint_left]
      intro x hx hmem
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      have hxb : x.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hx
      have hyb : y.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hy
      omega
    obtain ⟨T, hT_meas, hpre_eq⟩ := shiftEquiv_preimage_cylinder n s hS_meas
    have hC_meas : MeasurableSet Cset := MeasurableSet.of_mem_measurableCylinders hC_cyl
    have hind : ν (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset) = ν Cset * ν Cset := by
      have hmeas_shift : ν (((shiftEquiv α)^[n]) ⁻¹' Cset) = ν Cset :=
        (hmp.iterate n).measure_preimage hC_meas.nullMeasurableSet
      rw [hpre_eq, infinitePi_cylinder_inter_eq_mul p hdisj hS_meas hT_meas, ← hpre_eq, hmeas_shift]
    have hind_real : ν.real (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset) = ν.real Cset * ν.real Cset := by
      simp [Measure.real, hind, ENNReal.toReal_mul]
    have hsym_real : ν.real (symmDiff Cset A) < δ := by
      have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hAC
      rwa [ENNReal.toReal_ofReal (le_of_lt hδ_pos)] at hlt
    have hle_CA : ν.real (Cset \ A) ≤ δ :=
      (measureReal_mono (fun x hx => Set.mem_symmDiff.mpr (Or.inl hx) : Cset \ A ⊆ symmDiff Cset A)).trans hsym_real.le
    have hle_AC : ν.real (A \ Cset) ≤ δ :=
      (measureReal_mono (fun x hx => Set.mem_symmDiff.mpr (Or.inr hx) : A \ Cset ⊆ symmDiff Cset A)).trans hsym_real.le
    have hsub_ud : ∀ s t : Set (ℤ → α), s ⊆ t ∪ (s \ t) := fun s t x hx => by
      by_cases ht : x ∈ t; exact Or.inl ht; exact Or.inr ⟨hx, ht⟩
    have hdiff_CA : |ν.real Cset - ν.real A| ≤ δ := by
      have h1 : ν.real Cset - ν.real A ≤ ν.real (Cset \ A) := by
        have := measureReal_mono (μ := ν) (hsub_ud Cset A)
        have hle := measureReal_union_le (μ := ν) A (Cset \ A)
        linarith
      have h2 : ν.real A - ν.real Cset ≤ ν.real (A \ Cset) := by
        have := measureReal_mono (μ := ν) (hsub_ud A Cset)
        have hle := measureReal_union_le (μ := ν) Cset (A \ Cset)
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff_inter : |ν.real (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset) - ν.real A| ≤ 2 * δ := by
      have hA_eq_inter : ν.real (A ∩ ((shiftEquiv α)^[n]) ⁻¹' A) = ν.real A := by
        have hae : (A ∩ ((shiftEquiv α)^[n]) ⁻¹' A) =ᵐ[ν] A := by
          have := Filter.EventuallyEqSet.inter (Filter.EventuallyEqSet.rfl (s := A)) (hinv_n n)
          simpa using this
        simp [Measure.real, measure_congr hae]
      have hsub1 : (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset) \ (A ∩ ((shiftEquiv α)^[n]) ⁻¹' A) ⊆
          (Cset \ A) ∪ ((shiftEquiv α)^[n]) ⁻¹' (Cset \ A) := by
        intro ω ⟨⟨h1, h2⟩, hnot⟩
        by_cases hA1 : ω ∈ A
        · right; refine ⟨h2, fun hA2 => hnot ⟨hA1, hA2⟩⟩
        · left; exact ⟨h1, hA1⟩
      have hsub2 : (A ∩ ((shiftEquiv α)^[n]) ⁻¹' A) \ (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset) ⊆
          (A \ Cset) ∪ ((shiftEquiv α)^[n]) ⁻¹' (A \ Cset) := by
        intro ω ⟨⟨h1, h2⟩, hnot⟩
        by_cases hC1 : ω ∈ Cset
        · right; refine ⟨h2, fun hC2 => hnot ⟨hC1, hC2⟩⟩
        · left; exact ⟨h1, hC1⟩
      have hshift_CA : ν.real (((shiftEquiv α)^[n]) ⁻¹' (Cset \ A)) = ν.real (Cset \ A) := by
        unfold Measure.real; congr 1
        exact (hmp.iterate n).measure_preimage (hC_meas.diff hA_meas).nullMeasurableSet
      have hshift_AC : ν.real (((shiftEquiv α)^[n]) ⁻¹' (A \ Cset)) = ν.real (A \ Cset) := by
        unfold Measure.real; congr 1
        exact (hmp.iterate n).measure_preimage (hA_meas.diff hC_meas).nullMeasurableSet
      have h1 : ν.real (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset) - ν.real A ≤ 2 * δ := by
        rw [← hA_eq_inter]
        have hm := measureReal_mono (μ := ν)
          (hsub_ud (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset) (A ∩ ((shiftEquiv α)^[n]) ⁻¹' A))
        have hu := measureReal_union_le (μ := ν)
          (A ∩ ((shiftEquiv α)^[n]) ⁻¹' A)
          ((Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset) \ (A ∩ ((shiftEquiv α)^[n]) ⁻¹' A))
        have hsd := (measureReal_mono (μ := ν) hsub1).trans
          (measureReal_union_le (μ := ν) (Cset \ A) (((shiftEquiv α)^[n]) ⁻¹' (Cset \ A)))
        linarith
      have h2 : ν.real A - ν.real (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset) ≤ 2 * δ := by
        rw [← hA_eq_inter]
        have hm := measureReal_mono (μ := ν)
          (hsub_ud (A ∩ ((shiftEquiv α)^[n]) ⁻¹' A) (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset))
        have hu := measureReal_union_le (μ := ν)
          (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset)
          ((A ∩ ((shiftEquiv α)^[n]) ⁻¹' A) \ (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset))
        have hsd := (measureReal_mono (μ := ν) hsub2).trans
          (measureReal_union_le (μ := ν) (A \ Cset) (((shiftEquiv α)^[n]) ⁻¹' (A \ Cset)))
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hCA_le1 : ν.real Cset ≤ 1 := by
      have := measureReal_mono (μ := ν) (Set.subset_univ Cset)
      simpa using this
    have hA_le1 : ν.real A ≤ 1 := by
      have := measureReal_mono (μ := ν) (Set.subset_univ A)
      simpa using this
    have hC_nn : 0 ≤ ν.real Cset := measureReal_nonneg
    have hA_nn : 0 ≤ ν.real A := measureReal_nonneg
    have hsq_diff : |ν.real Cset * ν.real Cset - ν.real A * ν.real A| ≤ 2 * δ := by
      have hfact : ν.real Cset * ν.real Cset - ν.real A * ν.real A =
          (ν.real Cset + ν.real A) * (ν.real Cset - ν.real A) := by ring
      rw [hfact, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [hdiff_CA]
    have hδ_le : δ ≤ ε / 4 := min_le_left _ _
    have htri : |ν.real A - ν.real A * ν.real A| ≤
        |ν.real A - ν.real (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset)| +
        |ν.real Cset * ν.real Cset - ν.real A * ν.real A| := by
      rw [hind_real]
      exact abs_sub_le _ _ _
    rw [abs_sub_comm (ν.real A) (ν.real (Cset ∩ ((shiftEquiv α)^[n]) ⁻¹' Cset))] at htri
    linarith
  have hzero_or_one : ν.real A = 0 ∨ ν.real A = 1 := by
    have : ν.real A * (ν.real A - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rw [eventuallyEmptyOrUniv_iff']
  rcases hzero_or_one with h0 | h1
  · left
    have hμ0 : ν A = 0 := by
      have := congrArg ENNReal.ofReal h0
      simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν A)] using this
    have hμA0 : ν A0 = 0 := by rwa [← measure_congr hA_ae]
    exact ae_iff.mpr (by simpa using hμA0)
  · right
    have hμ1 : ν A = 1 := by
      have := congrArg ENNReal.ofReal h1
      simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν A)] using this
    have hμc : ν Aᶜ = 0 := by
      rw [measure_compl hA_meas (measure_ne_top ν A), hμ1, measure_univ, tsub_self]
    have hμA0c : ν A0ᶜ = 0 := by rwa [← measure_congr hA_ae.compl]
    exact ae_iff.mpr (by simpa [Set.compl_def] using hμA0c)

/-! ### Properties of `ProbabilityTheory.expMeasure 1` -/

lemma expMeasure_one_isProb : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

lemma expMeasure_one_eq_withDensity :
    expMeasure (1 : ℝ) = volume.withDensity (fun x : ℝ =>
      ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)) := by
  simp only [expMeasure, gammaMeasure]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp [Real.volume_singleton] : volume ({(0 : ℝ)} : Set ℝ)ᶜᶜ = 0)] with x hx
  have hne : x ≠ 0 := hx
  rw [gammaPDF]
  by_cases h : 0 < x
  · simp [gammaPDFReal, Real.Gamma_one, h, le_of_lt h]
  · have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    simp [gammaPDFReal, not_lt.mpr (le_of_lt hlt), not_le.mpr hlt]

private lemma expDensity_measurable :
    Measurable (fun x : ℝ => ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  exact Measurable.ite measurableSet_Ici (Real.continuous_exp.measurable.comp measurable_neg)
    measurable_const

private lemma exp_x_integrableOn_Ioi :
    IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun x : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * x)) (Set.Ioi 0) volume :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  rw [Real.norm_of_nonneg (mul_nonneg hx0 (le_of_lt (Real.exp_pos _)))]
  have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have h2 : x ≤ 2 * Real.exp (x / 2) := by linarith
  calc x * Real.exp (-x)
      ≤ (2 * Real.exp (x / 2)) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
    _ = 2 * Real.exp (x / 2 + -x) := by rw [mul_assoc, ← Real.exp_add]
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * x) := by congr 2; ring

lemma expMeasure_one_ae_pos : ∀ᵐ x ∂(expMeasure (1 : ℝ)), 0 < x := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  rw [ae_iff]
  have hcdf : cdf (expMeasure (1 : ℝ)) 0 = 0 := by
    simp [cdf_expMeasure_eq zero_lt_one]
  have h0 : (expMeasure (1 : ℝ)).real (Set.Iic 0) = 0 := by
    rw [← cdf_eq_real, hcdf]
  have hle : (expMeasure (1 : ℝ)) (Set.Iic 0) = 0 := by
    have := congrArg ENNReal.ofReal h0
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using this
  have heq : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
  rw [heq, hle]

lemma expMeasure_one_Ici_one_pos : 0 < expMeasure (1 : ℝ) (Set.Ici 1) := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  have hcdf : cdf (expMeasure (1 : ℝ)) 1 = 1 - Real.exp (-1) := by
    simp [cdf_expMeasure_eq zero_lt_one]
  have hlt1 : (expMeasure (1 : ℝ)) (Set.Iic 1) < 1 := by
    have hreal : (expMeasure (1 : ℝ)).real (Set.Iic 1) = 1 - Real.exp (-1) := by
      rw [← cdf_eq_real, hcdf]
    have hlt : (expMeasure (1 : ℝ)).real (Set.Iic 1) < 1 := by
      rw [hreal]; linarith [Real.exp_pos (-1)]
    have h := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  have hpos_gt : 0 < (expMeasure (1 : ℝ)) (Set.Ioi 1) := by
    have hcompl : (expMeasure (1 : ℝ)) (Set.Ioi 1) = 1 - (expMeasure (1 : ℝ)) (Set.Iic 1) := by
      have : Set.Ioi (1 : ℝ) = (Set.Iic 1)ᶜ := by ext x; simp
      rw [this, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
    rw [hcompl]
    exact tsub_pos_of_lt hlt1
  exact lt_of_lt_of_le hpos_gt (measure_mono Set.Ioi_subset_Ici_self)

private lemma expDensity_smul_eq :
    (fun x : ℝ => (ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)).toReal • x) =
      Set.indicator (Set.Ioi 0) (fun x : ℝ => x * Real.exp (-x)) := by
  funext x
  by_cases h : 0 < x
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from h), ite_eq_left (le_of_lt h),
      ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _)), smul_eq_mul, mul_comm]
  · push Not at h
    by_cases h0 : x = 0
    · subst h0; simp
    · have hneg : ¬ 0 ≤ x := not_le.mpr (lt_of_le_of_ne h h0)
      rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from not_lt.mpr h), ite_eq_right hneg]
      simp

lemma expMeasure_one_integrable_id : Integrable (fun x : ℝ => x) (expMeasure (1 : ℝ)) := by
  rw [expMeasure_one_eq_withDensity]
  rw [integrable_withDensity_iff_integrable_smul₀'
    expDensity_measurable.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [expDensity_smul_eq, integrable_indicator_iff measurableSet_Ioi]
  exact exp_x_integrableOn_Ioi

lemma expMeasure_one_integral_id : ∫ x : ℝ, x ∂(expMeasure (1 : ℝ)) = 1 := by
  rw [expMeasure_one_eq_withDensity]
  rw [integral_withDensity_eq_integral_toReal_smul expDensity_measurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [expDensity_smul_eq, integral_indicator measurableSet_Ioi]
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(t + 1) * Real.exp (-t)) (x * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) x := ((hasDerivAt_id x).add_const 1).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  have htend : Tendsto (fun t : ℝ => -(t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hsum := hsub.add hexp
      rw [add_zero] at hsum
      exact hsum.congr fun t => by ring
    have h2 := h1.neg; rw [neg_zero] at h2; exact h2.congr fun t => by ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv exp_x_integrableOn_Ioi htend
  simpa using hval

/-! ### The Section 5.3.1 VAR(1) covariate process and main theorem -/

/-- Canonical sample space for Section 5.3.1: two-sided sequences of `(innovation, mark)` pairs. -/
abbrev Ω_iid : Type := ℤ → ℝ × ℝ

/-- Product probability measure on `Ω_iid` with innovation law `μ_ε` and `Exp(1)` marks. -/
def ν_iid (μ_ε : Measure ℝ) : Measure Ω_iid :=
  Measure.infinitePi (fun _ : ℤ => μ_ε.prod (expMeasure (1 : ℝ)))

instance instIsProbabilityMeasure_ν_iid (μ_ε : Measure ℝ) [IsProbabilityMeasure μ_ε] :
    IsProbabilityMeasure (ν_iid μ_ε) := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  unfold ν_iid; infer_instance

/-- Clamp `x` into `[-R, R]`, agreeing with `id` a.s. when `μ_ε` is supported in `[-R, R]`. -/
def clampR (R x : ℝ) : ℝ := max (-R) (min R x)

lemma clampR_abs_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampR R x| ≤ R := by
  unfold clampR
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampR_eq_self {R x : ℝ} (hx : |x| ≤ R) : clampR R x = x := by
  unfold clampR
  rw [abs_le] at hx
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma clampR_measurable (R : ℝ) : Measurable (clampR R) :=
  measurable_const.max (measurable_const.min measurable_id)

/-- The 1D VAR(1) covariate `X₀(ω) = ∑_{k≥0} 0.95^k ε_{-k}` (clamped to `[-R, R]`). -/
def X₀_531 (R : ℝ) (ω : Ω_iid) : ℝ :=
  ∑' k : ℕ, (0.95 : ℝ) ^ k * clampR R (ω (-(k : ℤ))).1

lemma summable_X₀_531 {R : ℝ} (hR : 0 ≤ R) (ω : Ω_iid) :
    Summable (fun k : ℕ => (0.95 : ℝ) ^ k * clampR R (ω (-(k : ℤ))).1) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (0.95 : ℝ) ^ k * R)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right R) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (clampR_abs_le hR _) (by positivity)

lemma X₀_531_abs_le {R : ℝ} (hR : 0 ≤ R) (ω : Ω_iid) : |X₀_531 R ω| ≤ 20 * R := by
  unfold X₀_531
  calc |∑' k : ℕ, (0.95 : ℝ) ^ k * clampR R (ω (-(k : ℤ))).1|
      ≤ ∑' k : ℕ, ‖(0.95 : ℝ) ^ k * clampR R (ω (-(k : ℤ))).1‖ :=
        norm_tsum_le_tsum_norm (summable_X₀_531 hR ω).norm
    _ ≤ ∑' k : ℕ, (0.95 : ℝ) ^ k * R := by
        refine Summable.tsum_le_tsum (fun k => ?_) (summable_X₀_531 hR ω).norm
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right R)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (clampR_abs_le hR _) (by positivity)
    _ = (∑' k : ℕ, (0.95 : ℝ) ^ k) * R := tsum_mul_right
    _ = 20 * R := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

lemma X₀_531_measurable (R : ℝ) : Measurable (X₀_531 R) := by
  unfold X₀_531
  refine Measurable.tsum fun k => ?_
  exact measurable_const.mul ((clampR_measurable R).comp (measurable_fst.comp (measurable_pi_apply _)))

/-- Exact VAR(1) recursion `X₀(T ω) = 0.95 * X₀(ω) + clampR R (ω 1).1` everywhere. -/
lemma X₀_531_recursion {R : ℝ} (hR : 0 ≤ R) (ω : Ω_iid) :
    X₀_531 R (shiftEquiv (ℝ × ℝ) ω) = 0.95 * X₀_531 R ω + clampR R (ω 1).1 := by
  unfold X₀_531
  rw [(summable_X₀_531 hR (shiftEquiv (ℝ × ℝ) ω)).tsum_eq_zero_add]
  have h0 : (0.95 : ℝ) ^ 0 * clampR R (shiftEquiv (ℝ × ℝ) ω (-((0 : ℕ) : ℤ))).1 =
      clampR R (ω 1).1 := by
    simp [shiftEquiv_apply]
  have htail : (∑' k : ℕ, (0.95 : ℝ) ^ (k + 1) * clampR R (shiftEquiv (ℝ × ℝ) ω (-((k + 1 : ℕ) : ℤ))).1) =
      0.95 * ∑' k : ℕ, (0.95 : ℝ) ^ k * clampR R (ω (-(k : ℤ))).1 := by
    rw [← tsum_mul_left]
    congr 1; funext k
    simp only [shiftEquiv_apply, pow_succ]
    have hidx : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
    rw [hidx]; ring
  rw [h0, htail]; ring

/-- The covariate intensity factor `b₀(ω) = exp(g₀(X₀(ω)))`. -/
def b₀_531 (R : ℝ) (g₀ : ℝ → ℝ) (ω : Ω_iid) : ℝ :=
  Real.exp (g₀ (X₀_531 R ω))

lemma b₀_531_pos (R : ℝ) (g₀ : ℝ → ℝ) (ω : Ω_iid) : 0 < b₀_531 R g₀ ω :=
  Real.exp_pos _

lemma b₀_531_measurable {R : ℝ} {g₀ : ℝ → ℝ} (hg : Continuous g₀) :
    Measurable (b₀_531 R g₀) :=
  Real.continuous_exp.measurable.comp (hg.measurable.comp (X₀_531_measurable R))

/-- Uniform positive lower and upper bounds on `b₀_531` from compactness of `[-20R, 20R]`. -/
lemma b₀_531_bounds {R : ℝ} (hR : 0 ≤ R) {g₀ : ℝ → ℝ} (hg : Continuous g₀) :
    ∃ m M : ℝ, 0 < m ∧ ∀ ω : Ω_iid, m ≤ b₀_531 R g₀ ω ∧ b₀_531 R g₀ ω ≤ M := by
  have hcomp : IsCompact (Set.Icc (-20 * R) (20 * R)) := isCompact_Icc
  have hne : (Set.Icc (-20 * R) (20 * R)).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨xmin, _, hmin⟩ := hcomp.exists_isMinOn hne hg.continuousOn
  obtain ⟨xmax, _, hmax⟩ := hcomp.exists_isMaxOn hne hg.continuousOn
  refine ⟨Real.exp (g₀ xmin), Real.exp (g₀ xmax), Real.exp_pos _, fun ω => ?_⟩
  have hmem : X₀_531 R ω ∈ Set.Icc (-20 * R) (20 * R) := by
    have := abs_le.mp (X₀_531_abs_le hR ω)
    exact ⟨by linarith, by linarith⟩
  exact ⟨Real.exp_le_exp.mpr (hmin hmem), Real.exp_le_exp.mpr (hmax hmem)⟩

/-- The `Exp(1)` waiting mark `E₀(ω) = max 0 (ω 0).2` (equals `(ω 0).2` a.s.). -/
def E₀_531 (ω : Ω_iid) : ℝ := max 0 (ω 0).2

lemma E₀_531_nonneg (ω : Ω_iid) : 0 ≤ E₀_531 ω := le_max_left _ _

lemma E₀_531_measurable : Measurable E₀_531 :=
  measurable_const.max (measurable_snd.comp (measurable_pi_apply 0))

private lemma ν_iid_map_snd_zero (μ_ε : Measure ℝ) [IsProbabilityMeasure μ_ε] :
    (ν_iid μ_ε).map (fun ω : Ω_iid => (ω 0).2) = expMeasure (1 : ℝ) := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  have h1 : (ν_iid μ_ε).map (fun ω : Ω_iid => ω 0) = μ_ε.prod (expMeasure (1 : ℝ)) :=
    Measure.infinitePi_map_eval (fun _ : ℤ => μ_ε.prod (expMeasure (1 : ℝ))) 0
  have hcomp : (fun ω : Ω_iid => (ω 0).2) = Prod.snd ∘ (fun ω : Ω_iid => ω 0) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_pi_apply 0), h1, Measure.map_snd_prod,
    measure_univ, one_smul]

private def mFst531 (i : ℤ) : MeasurableSpace Ω_iid :=
  MeasurableSpace.comap (fun ω : Ω_iid => (ω i).1) inferInstance

private def mPastPair531 (i : ℤ) : MeasurableSpace Ω_iid :=
  if i = 0 then mFst531 i else MeasurableSpace.comap (fun ω : Ω_iid => ω i) inferInstance

private def mSnd0_531 : MeasurableSpace Ω_iid :=
  MeasurableSpace.comap (fun ω : Ω_iid => (ω 0).2) inferInstance

private lemma measurable_pi_iid (i : ℤ) : Measurable (fun ω : Ω_iid => ω i) :=
  measurable_pi_apply i

/-- Key independence lemma: the waiting mark `(ω 0).2` is independent of all first coordinates
`(ω i).1` (`i ∈ ℤ`) and all second coordinates `(ω j).2` (`j ≠ 0`). -/
private lemma indep_snd_zero_of_fst_and_past (μ_ε : Measure ℝ) [IsProbabilityMeasure μ_ε]
    (s : Finset ℤ) :
    Indep (⨆ i ∈ (s : Set ℤ), mPastPair531 i) mSnd0_531 (ν_iid μ_ε) := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  let ν := ν_iid μ_ε
  let I : Finset ℤ := insert 0 s
  let P : Set (Set Ω_iid) :=
    {U | ∃ t : ℤ → Set (ℝ × ℝ),
      (∀ i ∈ s, MeasurableSet (t i) ∧ (i = 0 → ∃ u : Set ℝ, MeasurableSet u ∧ t i = Prod.fst ⁻¹' u)) ∧
      U = ⋂ i ∈ s, (fun ω : Ω_iid => ω i) ⁻¹' t i}
  have hP_pi : IsPiSystem P := by
    rintro U ⟨t₁, ht₁, rfl⟩ V ⟨t₂, ht₂, rfl⟩ _
    refine ⟨fun i => t₁ i ∩ t₂ i, fun i hi => ⟨(ht₁ i hi).1.inter (ht₂ i hi).1, fun hi0 => ?_⟩, ?_⟩
    · obtain ⟨u₁, hu₁, h1eq⟩ := (ht₁ i hi).2 hi0
      obtain ⟨u₂, hu₂, h2eq⟩ := (ht₂ i hi).2 hi0
      refine ⟨u₁ ∩ u₂, hu₁.inter hu₂, ?_⟩
      change t₁ i ∩ t₂ i = _
      rw [h1eq, h2eq]; rfl
    · ext ω; simp [forall_and]
  have hgen : ⨆ i ∈ (s : Set ℤ), mPastPair531 i ≤ MeasurableSpace.generateFrom P := by
    refine iSup₂_le fun i hi => ?_
    by_cases hi0 : i = 0
    · subst hi0
      rintro _ ⟨u, hu, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨fun j => if j = 0 then Prod.fst ⁻¹' u else Set.univ, ?_, ?_⟩
      · intro j _
        by_cases hj : j = 0
        · subst hj; exact ⟨measurable_fst hu, fun _ => ⟨u, hu, rfl⟩⟩
        · exact ⟨by simp [hj], fun h => absurd h hj⟩
      · ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
        constructor
        · intro hω j _; by_cases hj : j = 0 <;> simp [hj, hω]
        · intro h; simpa using h 0 hi
    · intro U hU
      have hpp : mPastPair531 i = MeasurableSpace.comap (fun ω : Ω_iid => ω i) inferInstance := by
        simp [mPastPair531, hi0]
      rw [hpp] at hU
      obtain ⟨V, hV, rfl⟩ := hU
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨fun j => if j = i then V else Set.univ, ?_, ?_⟩
      · intro j _
        by_cases hj : j = i
        · subst hj; exact ⟨by simpa using hV, fun h => absurd h hi0⟩
        · exact ⟨by simp [hj], fun _ => ⟨Set.univ, MeasurableSet.univ, by simp [hj]⟩⟩
      · ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
        constructor
        · intro hω j _; by_cases hj : j = i <;> simp [hj, hω]
        · intro h; simpa using h i hi
  have hInd_gen : Indep (MeasurableSpace.generateFrom P) mSnd0_531 ν := by
    have hP_meas : ∀ U ∈ P, MeasurableSet U := fun U ⟨t, ht, hU⟩ => by
      rw [hU]
      exact MeasurableSet.biInter s.countable_toSet fun i hi => (measurable_pi_iid i) (ht i hi).1
    let Q : Set (Set Ω_iid) := {B | MeasurableSet[mSnd0_531] B}
    have hQ_meas : ∀ B ∈ Q, MeasurableSet B := fun B hB =>
      ((measurable_snd.comp (measurable_pi_iid 0)).comap_le) B hB
    have hQ_pi : IsPiSystem Q := fun B₁ hB₁ B₂ hB₂ _ =>
      @MeasurableSet.inter Ω_iid mSnd0_531 B₁ B₂ hB₁ hB₂
    have hQ_gen : mSnd0_531 = MeasurableSpace.generateFrom Q :=
      (@MeasurableSpace.generateFrom_measurableSet Ω_iid mSnd0_531).symm
    rw [hQ_gen]
    refine IndepSets.indep' hP_meas hQ_meas hP_pi hQ_pi ?_
    rw [IndepSets_iff]
    intro U B hU hB
    obtain ⟨t, ht, rfl⟩ := hU
    change MeasurableSet[mSnd0_531] B at hB
    rw [mSnd0_531] at hB
    obtain ⟨tB, htB, rfl⟩ := hB
    let S_U : ℤ → Set (ℝ × ℝ) := fun i => if i ∈ s then t i else Set.univ
    let S_B : ℤ → Set (ℝ × ℝ) := fun i => if i = 0 then Prod.snd ⁻¹' tB else Set.univ
    have hU_eq : (⋂ i ∈ s, (fun ω : Ω_iid => ω i) ⁻¹' t i) = Set.pi (I : Set ℤ) S_U := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, S_U]
      constructor
      · intro h i _; by_cases hi : i ∈ s <;> simp [hi, h]
      · intro h i hi; simpa [hi] using h i (Finset.mem_insert_of_mem hi)
    have hB_eq : (fun ω : Ω_iid => (ω 0).2) ⁻¹' tB = Set.pi (I : Set ℤ) S_B := by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, S_B]
      constructor
      · intro h i _; by_cases hi : i = 0 <;> simp [hi, h]
      · intro h; simpa using h 0 (Finset.mem_insert_self 0 s)
    have hUB_eq : Set.pi (I : Set ℤ) S_U ∩ Set.pi (I : Set ℤ) S_B =
        Set.pi (I : Set ℤ) (fun i => S_U i ∩ S_B i) := by ext ω; simp [forall_and]
    have hSU_m : ∀ i ∈ I, MeasurableSet (S_U i) := fun i _ => by
      dsimp [S_U]; by_cases hi : i ∈ s <;> [simpa [hi] using (ht i hi).1; simp [hi]]
    have hSB_m : ∀ i ∈ I, MeasurableSet (S_B i) := fun i _ => by
      dsimp [S_B]; by_cases hi : i = 0 <;> [simpa [hi] using measurable_snd htB; simp [hi]]
    rw [hU_eq, hB_eq, hUB_eq]
    dsimp [ν, ν_iid]
    rw [Measure.infinitePi_pi _ (fun i hi => (hSU_m i hi).inter (hSB_m i hi)),
      Measure.infinitePi_pi _ hSU_m,
      Measure.infinitePi_pi _ hSB_m,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [S_U, S_B]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases h0s : (0 : ℤ) ∈ s
      · obtain ⟨u, hu, hu_eq⟩ := (ht 0 h0s).2 rfl
        simp only [h0s, ite_true, hu_eq]
        have h1 : (Prod.fst ⁻¹' u ∩ Prod.snd ⁻¹' tB : Set (ℝ × ℝ)) = u ×ˢ tB := rfl
        have h2 : (Prod.fst ⁻¹' u : Set (ℝ × ℝ)) = u ×ˢ Set.univ := by ext p; simp
        have h3 : (Prod.snd ⁻¹' tB : Set (ℝ × ℝ)) = Set.univ ×ˢ tB := by ext p; simp
        rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
          measure_univ, measure_univ, mul_one, one_mul]
      · simp [h0s]
    · simp [hi0]
  exact indep_of_indep_of_le_left hInd_gen hgen

private def mPastSeq531 (n : ℕ) : MeasurableSpace Ω_iid :=
  ⨆ i ∈ ((Finset.range n).image (fun k : ℕ => -(k : ℤ)) : Set ℤ), mPastPair531 i

private def mPastAll531 : MeasurableSpace Ω_iid := ⨆ n : ℕ, mPastSeq531 n

private def mStrictPastSeq531 (n : ℕ) : MeasurableSpace Ω_iid :=
  ⨆ i ∈ ((Finset.range n).image (fun k : ℕ => -((k + 1 : ℕ) : ℤ)) : Set ℤ), mPastPair531 i

private def mStrictPast531 : MeasurableSpace Ω_iid := ⨆ n : ℕ, mStrictPastSeq531 n

private lemma measurable_tsum_with (m : MeasurableSpace Ω_iid) (f : ℕ → Ω_iid → ℝ)
    (hf : ∀ k, @Measurable Ω_iid ℝ m _ (f k)) :
    @Measurable Ω_iid ℝ m _ (fun ω => ∑' k, f k ω) :=
  letI : MeasurableSpace Ω_iid := m
  Measurable.tsum hf

private lemma measurable_iSup_with (m : MeasurableSpace Ω_iid) (f : ℕ → Ω_iid → ℝ)
    (hf : ∀ k, @Measurable Ω_iid ℝ m _ (f k)) :
    @Measurable Ω_iid ℝ m _ (fun ω => ⨆ k, f k ω) :=
  letI : MeasurableSpace Ω_iid := m
  Measurable.iSup hf

/-- `E₀_531` is independent of `b₀_531`. -/
lemma E₀_531_indep_b₀_531 (μ_ε : Measure ℝ) [IsProbabilityMeasure μ_ε]
    {R : ℝ} {g₀ : ℝ → ℝ} (hg : Continuous g₀) :
    IndepFun (b₀_531 R g₀) E₀_531 (ν_iid μ_ε) := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  have hmono : Monotone mPastSeq531 := fun m n hmn =>
    biSup_mono (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono hmn)))
  have hle_m : ∀ n, mPastSeq531 n ≤ MeasurableSpace.pi := fun n =>
    iSup_le fun i => iSup_le fun _ => by
      dsimp [mPastPair531]; split_ifs
      · exact (measurable_fst.comp (measurable_pi_iid i)).comap_le
      · exact (measurable_pi_iid i).comap_le
  have hInd_all : Indep mPastAll531 mSnd0_531 (ν_iid μ_ε) :=
    indep_iSup_of_monotone (fun n => indep_snd_zero_of_fst_and_past μ_ε _) hle_m
      ((measurable_snd.comp (measurable_pi_iid 0)).comap_le) hmono
  have hX_meas_all : @Measurable Ω_iid ℝ mPastAll531 _ (X₀_531 R) := by
    have hterm : ∀ k : ℕ,
        @Measurable Ω_iid ℝ mPastAll531 _
          (fun ω : Ω_iid => (0.95 : ℝ) ^ k * clampR R (ω (-(k : ℤ))).1) := by
      intro k
      have hmem : -(k : ℤ) ∈ ((Finset.range (k + 1)).image (fun j : ℕ => -(j : ℤ)) : Set ℤ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      have hfst_le : mFst531 (-(k : ℤ)) ≤ mPastPair531 (-(k : ℤ)) := by
        dsimp [mPastPair531]; split_ifs
        · exact le_rfl
        · change MeasurableSpace.comap (Prod.fst ∘ fun ω : Ω_iid => ω (-(k : ℤ))) _ ≤ _
          rw [← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono measurable_fst.comap_le
      have hle : mFst531 (-(k : ℤ)) ≤ mPastAll531 :=
        le_trans hfst_le (le_trans (le_biSup (f := mPastPair531) hmem) (le_iSup mPastSeq531 (k + 1)))
      have h1 : @Measurable Ω_iid ℝ mPastAll531 _ (fun ω : Ω_iid => (ω (-(k : ℤ))).1) :=
        (comap_measurable (fun ω : Ω_iid => (ω (-(k : ℤ))).1)).mono hle le_rfl
      exact (measurable_const (a := (0.95 : ℝ) ^ k)).mul ((clampR_measurable R).comp h1)
    exact measurable_tsum_with mPastAll531 _ hterm
  have hb_meas_all : @Measurable Ω_iid ℝ mPastAll531 _ (b₀_531 R g₀) :=
    (Real.continuous_exp.measurable.comp hg.measurable).comp hX_meas_all
  have hE_meas_0 : @Measurable Ω_iid ℝ mSnd0_531 _ E₀_531 :=
    (@measurable_const ℝ Ω_iid _ mSnd0_531 0).max (comap_measurable (fun ω : Ω_iid => (ω 0).2))
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hInd_all hE_meas_0.comap_le)
    hb_meas_all.comap_le

lemma E₀_531_mean_eq_one (μ_ε : Measure ℝ) [IsProbabilityMeasure μ_ε] :
    Integrable E₀_531 (ν_iid μ_ε) ∧ ∫ ω, E₀_531 ω ∂(ν_iid μ_ε) = 1 := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  have hmap := ν_iid_map_snd_zero μ_ε
  have hm_snd : Measurable (fun ω : Ω_iid => (ω 0).2) := measurable_snd.comp (measurable_pi_apply 0)
  have hae_eq : E₀_531 =ᵐ[ν_iid μ_ε] (fun ω : Ω_iid => (ω 0).2) := by
    have hpos : ∀ᵐ ω ∂(ν_iid μ_ε), 0 < (ω 0).2 := by
      rw [ae_iff]
      have : {ω : Ω_iid | ¬ 0 < (ω 0).2} = (fun ω => (ω 0).2) ⁻¹' Set.Iic 0 := by ext ω; simp
      rw [this, ← Measure.map_apply hm_snd measurableSet_Iic, hmap]
      have : Set.Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} := by ext x; simp
      rw [this, ← ae_iff]
      exact expMeasure_one_ae_pos
    filter_upwards [hpos] with ω hω
    exact max_eq_right (le_of_lt hω)
  have hint_raw : Integrable (fun ω : Ω_iid => (ω 0).2) (ν_iid μ_ε) := by
    have h := expMeasure_one_integrable_id
    rw [← hmap] at h
    exact (integrable_map_measure (measurable_id.aestronglyMeasurable) hm_snd.aemeasurable).mp h
  have hint : Integrable E₀_531 (ν_iid μ_ε) := hint_raw.congr hae_eq.symm
  have hval : ∫ ω, E₀_531 ω ∂(ν_iid μ_ε) = 1 := by
    rw [integral_congr_ae hae_eq]
    have h := integral_map (μ := ν_iid μ_ε) hm_snd.aemeasurable (f := id) (measurable_id.aestronglyMeasurable)
    rw [hmap] at h
    simp only [id_eq] at h
    rw [expMeasure_one_integral_id] at h
    exact h.symm
  exact ⟨hint, hval⟩

/-- Section 5.3.1 main theorem, supercritical regime (`1 < a * ∫ (1/b₀)`):
for any bounded-support innovation law `μ_ε`, continuous `g₀`, `a > 0`, `c > 0`,
there exists a stationary finite event-time solution `uStar` with convergence from
every start `u₀ ≥ c`, a Palm probability measure `suspMeasure (ν_iid μ_ε) τ` invariant
under the forward suspension flow `suspFlowPos`, a.s. convergence of the eq. (18)
past-event series, and the time-change intensity identity `cumInt = E₀(T^k ω)`. -/
private lemma measurable_phi_comp {β : Type*} [mβ : MeasurableSpace β]
    {a c : ℝ} (hc : 0 < c) {fb fu fE : β → ℝ}
    (hb : Measurable fb) (hu : Measurable fu) (hE : Measurable fE) :
    Measurable (fun ω => phi a c hc (fb ω) (fu ω) (fE ω)) := by
  unfold phi flow
  have h1 : Measurable (fun ω => if fu ω ≤ c then c
      else c + psiInv c hc (psi c (fu ω - c) - (a / fb ω) * fE ω)) :=
    Measurable.ite (measurableSet_le hu (measurable_const (a := c))) (measurable_const (a := c))
      ((measurable_const (a := c)).add ((psiInv_continuous hc).measurable.comp
        ((((hu.sub (measurable_const (a := c))).add
          ((measurable_const (a := c)).mul (Real.measurable_log.comp (hu.sub (measurable_const (a := c))))))).sub
          (((measurable_const (a := a)).div hb).mul hE))))
  exact h1.add (measurable_const (a := (1 : ℝ)))

private lemma tau_measurable {β : Type*} [MeasurableSpace β]
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {fb fu fE : β → ℝ}
    (hb : Measurable fb) (hu : Measurable fu) (hE : Measurable fE) :
    Measurable (fun ω => tau a c ha hc (fb ω) (fu ω) (fE ω)) := by
  refine measurable_of_Ioi fun t => ?_
  have hgood : MeasurableSet {ω : β | 0 < fb ω ∧ c ≤ fu ω ∧ 0 ≤ fE ω} :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) hb).inter
      ((measurableSet_le (measurable_const (a := c)) hu).inter
        (measurableSet_le (measurable_const (a := (0 : ℝ))) hE))
  have h_eq : (fun ω => tau a c ha hc (fb ω) (fu ω) (fE ω)) ⁻¹' Set.Ioi t =
      if 0 ≤ t then
        {ω | 0 < fb ω ∧ c ≤ fu ω ∧ 0 ≤ fE ω} ∩ {ω | cumInt a c (fb ω) (fu ω) t < fE ω}
      else Set.univ := by
    split_ifs with ht
    · ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hτ
        have hg : 0 < fb ω ∧ c ≤ fu ω ∧ 0 ≤ fE ω := by
          by_contra hng
          have : tau a c ha hc (fb ω) (fu ω) (fE ω) = 0 := by unfold tau; rw [dite_eq_right hng]
          linarith
        refine ⟨hg, ?_⟩
        rw [← cumInt_tau ha hc hg.1 hg.2.1 hg.2.2]
        exact cumInt_strictMono ha hc hg.1 hg.2.1 hτ
      · rintro ⟨hg, hlt⟩
        by_contra hge; push Not at hge
        have hle := (cumInt_strictMono ha hc hg.1 hg.2.1).monotone hge
        rw [cumInt_tau ha hc hg.1 hg.2.1 hg.2.2] at hle
        linarith
    · push Not at ht
      ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le ht (tau_nonneg ha hc (fb ω) (fu ω) (fE ω))
  rw [h_eq]
  split_ifs with ht
  · have hci : Measurable (fun ω => cumInt a c (fb ω) (fu ω) t) := by
      unfold cumInt
      exact hb.mul ((measurable_const.mul measurable_const).add
        (((hu.sub measurable_const).div_const a).mul measurable_const))
    exact hgood.inter (measurableSet_lt hci hE)
  · exact MeasurableSet.univ

theorem section531_supercritical
    (μ_ε : Measure ℝ) [IsProbabilityMeasure μ_ε]
    {R : ℝ} (hR : 0 ≤ R) {g₀ : ℝ → ℝ} (hg : Continuous g₀)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hsuper : 1 < a * ∫ ω, 1 / b₀_531 R g₀ ω ∂(ν_iid μ_ε)) :
    let T := shiftEquiv (ℝ × ℝ)
    let ν := ν_iid μ_ε
    let b₀ := b₀_531 R g₀
    let E₀ := E₀_531
    let uStar : Ω_iid → ℝ := fun ω => ⨆ n : ℕ, uBack a c hc T b₀ E₀ n ω
    let uC : Ω_iid → ℝ := fun ω => max c (uStar ω)
    let τ : Ω_iid → ℝ := fun ω => tau a c ha hc (b₀ ω) (uC ω) (E₀ ω)
    (∀ᵐ ω ∂ν, c ≤ uStar ω) ∧
    (∀ᵐ ω ∂ν, uStar (T ω) = phi a c hc (b₀ ω) (uStar ω) (E₀ ω)) ∧
    (∀ u₀ : ℝ, c ≤ u₀ →
      ∀ᵐ ω ∂ν, Tendsto (fun n => |uFwd a c hc T b₀ E₀ n ω u₀ - uStar (T^[n] ω)|) atTop (𝓝 0)) ∧
    IsProbabilityMeasure (suspMeasure ν τ) ∧
    (∀ t : ℝ, 0 ≤ t → MeasurePreserving (suspFlowPos T τ t) (suspMeasure ν τ) (suspMeasure ν τ)) ∧
    (∀ᵐ ω ∂ν, ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun n : ℕ => c + ∑ k ∈ Finset.range n, Real.exp (-a * (s + sumTauNeg T τ k ω)))
        atTop (𝓝 (c + (uC ω - c) * Real.exp (-a * s)))) ∧
    (∀ k : ℕ, ∀ ω : Ω_iid,
      cumInt a c (b₀ (T^[k] ω)) (uC (T^[k] ω))
        (tau a c ha hc (b₀ (T^[k] ω)) (uC (T^[k] ω)) (E₀ (T^[k] ω))) = E₀ (T^[k] ω)) := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  intro T ν b₀ E₀ uStar uC τ
  have hT : Ergodic T ν := infinitePi_shift_ergodic (μ_ε.prod (expMeasure (1 : ℝ)))
  have hb_meas : Measurable b₀ := b₀_531_measurable hg
  have hE_meas : Measurable E₀ := E₀_531_measurable
  have hb_pos : ∀ ω, 0 < b₀ ω := b₀_531_pos R g₀
  have hE_nn : ∀ ω, 0 ≤ E₀ ω := E₀_531_nonneg
  obtain ⟨m, M_b, hm_pos, hb_bd⟩ := b₀_531_bounds hR hg
  have hM_b_pos : 0 < M_b := lt_of_lt_of_le hm_pos (le_trans (hb_bd 0).1 (hb_bd 0).2)
  have ⟨hE_int, hE_mean1⟩ := E₀_531_mean_eq_one μ_ε
  have hEb_int : Integrable (fun ω => E₀ ω / b₀ ω) ν := by
    refine (hE_int.const_mul (1 / m)).mono' (hE_meas.div hb_meas).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (div_nonneg (hE_nn ω) (le_of_lt (hb_pos ω))), div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hm_pos (hb_bd ω).1) (hE_nn ω)
  have hEb_mean : ∫ ω, E₀ ω / b₀ ω ∂ν = ∫ ω, 1 / b₀ ω ∂ν := by
    have hind : IndepFun (fun ω => 1 / b₀ ω) E₀ ν :=
      (E₀_531_indep_b₀_531 μ_ε hg).comp (measurable_const.div measurable_id) measurable_id
    have heq : (fun ω => E₀ ω / b₀ ω) = (fun ω => (1 / b₀ ω) * E₀ ω) := by funext ω; ring
    rw [heq, hind.integral_fun_mul_eq_mul_integral
      (measurable_const.div hb_meas).aestronglyMeasurable hE_meas.aestronglyMeasurable,
      hE_mean1, mul_one]
  have hxi_int : ∀ θ : ℝ, Integrable (fun ω => 1 - θ * a * E₀ ω / b₀ ω) ν := fun θ => by
    have heq : (fun ω => 1 - θ * a * E₀ ω / b₀ ω) = (fun ω => 1 - (θ * a) * (E₀ ω / b₀ ω)) := by
      funext ω; ring
    rw [heq]; exact (integrable_const 1).sub (hEb_int.const_mul (θ * a))
  have hE_mean : ∀ θ : ℝ, ∫ ω, (1 - θ * a * E₀ ω / b₀ ω) ∂ν = 1 - θ * a * ∫ ω, 1 / b₀ ω ∂ν := fun θ => by
    have heq : (fun ω => 1 - θ * a * E₀ ω / b₀ ω) = (fun ω => 1 - (θ * a) * (E₀ ω / b₀ ω)) := by
      funext ω; ring
    rw [heq, integral_sub (integrable_const 1) (hEb_int.const_mul (θ * a)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hEb_mean]
  obtain ⟨hbdd, hge, htend, hrec⟩ := theorem1_part_i_stationary ha hc T hT hb_meas hE_meas
    hb_pos hE_nn hxi_int hE_mean hsuper
  have huStar_meas : Measurable uStar := Measurable.iSup fun n => by
    clear hbdd hge htend hrec
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact (measurable_phi_comp hc hb_meas ih hE_meas).comp T.symm.measurable
  have huC_meas : Measurable uC := measurable_const.max huStar_meas
  -- Show E₀ is independent of uStar (since uStar depends only on indices ≤ -1).
  have hE_indep_uStar : IndepFun uStar E₀ ν := by
    have hmono : Monotone mStrictPastSeq531 := fun m n hmn =>
      biSup_mono (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono hmn)))
    have hle_m : ∀ n, mStrictPastSeq531 n ≤ MeasurableSpace.pi := fun n =>
      iSup_le fun i => iSup_le fun _ => by
        dsimp [mPastPair531]; split_ifs
        · exact (measurable_fst.comp (measurable_pi_iid i)).comap_le
        · exact (measurable_pi_iid i).comap_le
    have hInd_all : Indep mStrictPast531 mSnd0_531 ν :=
      indep_iSup_of_monotone (fun n => indep_snd_zero_of_fst_and_past μ_ε _) hle_m
        ((measurable_snd.comp (measurable_pi_iid 0)).comap_le) hmono
    have hpair_le : ∀ k : ℕ,
        MeasurableSpace.comap (fun ω : Ω_iid => ω (-((k + 1 : ℕ) : ℤ))) inferInstance ≤
          mStrictPast531 := by
      intro k
      have hmem : -((k + 1 : ℕ) : ℤ) ∈
          ((Finset.range (k + 1)).image (fun j : ℕ => -((j + 1 : ℕ) : ℤ)) : Set ℤ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      have hpp : mPastPair531 (-((k + 1 : ℕ) : ℤ)) =
          MeasurableSpace.comap (fun ω : Ω_iid => ω (-((k + 1 : ℕ) : ℤ))) inferInstance := by
        dsimp [mPastPair531]
        exact ite_eq_right (by omega)
      rw [← hpp]
      exact le_trans (le_biSup (f := mPastPair531) hmem) (le_iSup mStrictPastSeq531 (k + 1))
    have huStar_mPast : @Measurable Ω_iid ℝ mStrictPast531 _ uStar := by
      have hcoord : ∀ k : ℕ,
          @Measurable Ω_iid (ℝ × ℝ) mStrictPast531 _
            (fun ω : Ω_iid => ω (-((k + 1 : ℕ) : ℤ))) :=
        fun k => (comap_measurable (fun ω : Ω_iid => ω (-((k + 1 : ℕ) : ℤ)))).mono
          (hpair_le k) le_rfl
      have hT_inv : ∀ m : ℕ, ∀ w : Ω_iid, T^[m] (T.symm^[m] w) = w := by
        intro m; induction m with
        | zero => intro w; rfl
        | succ m ih =>
          intro w
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply', T.apply_symm_apply, ih w]
      have hX_shift : ∀ k : ℕ,
          @Measurable Ω_iid ℝ mStrictPast531 _ (fun ω : Ω_iid => X₀_531 R (T.symm^[k + 1] ω)) := by
        intro k
        have hval : ∀ j : ℕ, ∀ ω : Ω_iid,
            (T.symm^[k + 1] ω (-(j : ℤ))).1 = (ω (-((j + k + 1 : ℕ) : ℤ))).1 := by
          intro j ω
          have h2 := congrFun (hT_inv (k + 1) ω) (-((j + k + 1 : ℕ) : ℤ))
          rw [show (T^[k + 1] (T.symm^[k + 1] ω)) (-((j + k + 1 : ℕ) : ℤ)) =
              (T.symm^[k + 1] ω) (-((j + k + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) from
            shiftEquiv_iterate_apply (k + 1) _ _] at h2
          have hidx2 : -((j + k + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) = -(j : ℤ) := by push_cast; ring
          rw [hidx2] at h2
          exact congrArg Prod.fst h2
        have hterm : ∀ j : ℕ,
            @Measurable Ω_iid ℝ mStrictPast531 _
              (fun ω : Ω_iid => (0.95 : ℝ) ^ j * clampR R (T.symm^[k + 1] ω (-(j : ℤ))).1) := by
          intro j
          simp_rw [hval j]
          have h1 : @Measurable Ω_iid ℝ mStrictPast531 _
              (fun ω : Ω_iid => clampR R (ω (-((j + k + 1 : ℕ) : ℤ))).1) :=
            ((clampR_measurable R).comp measurable_fst).comp (hcoord (j + k))
          exact (measurable_const (a := (0.95 : ℝ) ^ j)).mul h1
        exact measurable_tsum_with mStrictPast531 _ hterm
      have hE_shift : ∀ k : ℕ,
          @Measurable Ω_iid ℝ mStrictPast531 _ (fun ω : Ω_iid => E₀ (T.symm^[k + 1] ω)) := by
        intro k
        have hval : ∀ ω : Ω_iid, (T.symm^[k + 1] ω 0).2 = (ω (-((k + 1 : ℕ) : ℤ))).2 := by
          intro ω
          have h2 := congrFun (hT_inv (k + 1) ω) (-((k + 1 : ℕ) : ℤ))
          rw [show (T^[k + 1] (T.symm^[k + 1] ω)) (-((k + 1 : ℕ) : ℤ)) =
              (T.symm^[k + 1] ω) (-((k + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) from
            shiftEquiv_iterate_apply (k + 1) _ _] at h2
          have hidx2 : -((k + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
          rw [hidx2] at h2
          exact congrArg Prod.snd h2
        unfold E₀ E₀_531
        simp_rw [hval]
        exact (measurable_const (a := (0 : ℝ))).max (measurable_snd.comp (hcoord k))
      have huBack_meas : ∀ n k : ℕ,
          @Measurable Ω_iid ℝ mStrictPast531 _
            (fun ω : Ω_iid => uBack a c hc T b₀ E₀ n (T.symm^[k] ω)) := by
        intro n
        induction n with
        | zero => intro _; exact @measurable_const ℝ Ω_iid _ mStrictPast531 c
        | succ n ih =>
          intro k
          have hstep : (fun ω : Ω_iid => uBack a c hc T b₀ E₀ (n + 1) (T.symm^[k] ω)) =
              (fun ω => phi a c hc (b₀ (T.symm^[k + 1] ω))
                (uBack a c hc T b₀ E₀ n (T.symm^[k + 1] ω))
                (E₀ (T.symm^[k + 1] ω))) := by
            funext ω
            rw [uBack, Function.iterate_succ_apply']
          rw [hstep]
          have hb_k : @Measurable Ω_iid ℝ mStrictPast531 _
              (fun ω => b₀ (T.symm^[k + 1] ω)) :=
            (Real.continuous_exp.measurable.comp hg.measurable).comp (hX_shift k)
          exact @measurable_phi_comp Ω_iid mStrictPast531 a c hc _ _ _ hb_k (ih (k + 1)) (hE_shift k)
      exact measurable_iSup_with mStrictPast531 _ fun n => by
        simpa using huBack_meas n 0
    have hE_m0 : @Measurable Ω_iid ℝ mSnd0_531 _ E₀ :=
      (@measurable_const ℝ Ω_iid _ mSnd0_531 0).max (comap_measurable (fun ω : Ω_iid => (ω 0).2))
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hInd_all hE_m0.comap_le)
      huStar_mPast.comap_le
  -- Existence of a good set G = {uStar ≤ M_u, b₀ ≤ M_b, 1 ≤ E₀} of positive measure.
  have hE_pos_prob : ∃ (Mu Mb : ℝ), c ≤ Mu ∧ 0 < Mb ∧
      0 < ∫ ω, ({ω' | uStar ω' ≤ Mu ∧ b₀ ω' ≤ Mb ∧ 1 ≤ E₀ ω'} : Set Ω_iid).indicator
        (fun _ => (1 : ℝ)) ω ∂ν := by
    have htail_u : Tendsto (fun k : ℕ => ν {ω | (k : ℝ) < uStar ω}) atTop (𝓝 0) := by
      let U : ℕ → Set Ω_iid := fun k => {ω | (k : ℝ) < uStar ω}
      have hanti : Antitone U := fun i j hij ω hω => by
        dsimp [U] at hω ⊢
        have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
        linarith
      have hinter : (⋂ k : ℕ, U k) = ∅ := by
        ext ω; simp only [Set.mem_iInter, U, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
        exact exists_nat_ge (uStar ω)
      have h := tendsto_measure_iInter_atTop (μ := ν) (s := U)
        (fun k => (measurableSet_lt (measurable_const (a := (k : ℝ))) huStar_meas).nullMeasurableSet)
        hanti ⟨0, measure_ne_top ν (U 0)⟩
      rw [hinter, measure_empty] at h; exact h
    obtain ⟨k0, hk0⟩ := (htail_u.eventually (gt_mem_nhds (by norm_num : (0 : ENNReal) < 1 / 2))).exists
    let Mu : ℝ := max c (k0 : ℝ)
    have hMu_pos : 0 < ν {ω | uStar ω ≤ Mu} := by
      have hcompl : ν {ω | uStar ω ≤ Mu} = 1 - ν {ω | Mu < uStar ω} := by
        have : {ω : Ω_iid | uStar ω ≤ Mu} = {ω : Ω_iid | Mu < uStar ω}ᶜ := by ext ω; simp
        rw [this, measure_compl (measurableSet_lt measurable_const huStar_meas) (measure_ne_top ν _), measure_univ]
      rw [hcompl]
      have hlt : ν {ω | Mu < uStar ω} < 1 :=
        lt_of_le_of_lt (measure_mono fun ω hω => lt_of_le_of_lt (le_max_right c (k0 : ℝ)) hω)
          (lt_trans hk0 (by norm_num : (1 / 2 : ENNReal) < 1))
      exact tsub_pos_of_lt hlt
    have hE1_pos : 0 < ν {ω | 1 ≤ E₀ ω} := by
      have hmap := ν_iid_map_snd_zero μ_ε
      have hm_snd : Measurable (fun ω : Ω_iid => (ω 0).2) := measurable_snd.comp (measurable_pi_apply 0)
      have hsub : (fun ω : Ω_iid => (ω 0).2) ⁻¹' Set.Ici 1 ⊆ {ω | 1 ≤ E₀ ω} := fun ω hω =>
        le_trans hω (le_max_right 0 (ω 0).2)
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [← Measure.map_apply hm_snd measurableSet_Ici, hmap]
      exact expMeasure_one_Ici_one_pos
    have hG_eq : ({ω' : Ω_iid | uStar ω' ≤ Mu ∧ b₀ ω' ≤ M_b ∧ 1 ≤ E₀ ω'} : Set Ω_iid) =
        uStar ⁻¹' Set.Iic Mu ∩ E₀ ⁻¹' Set.Ici 1 := by
      ext ω; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hb_bd ω).2, h.2⟩⟩
    have hG_pos : 0 < ν {ω' | uStar ω' ≤ Mu ∧ b₀ ω' ≤ M_b ∧ 1 ≤ E₀ ω'} := by
      rw [hG_eq, hE_indep_uStar.measure_inter_preimage_eq_mul (s := Set.Iic Mu) (t := Set.Ici 1)
        measurableSet_Iic measurableSet_Ici]
      exact ENNReal.mul_pos hMu_pos.ne' hE1_pos.ne'
    refine ⟨Mu, M_b, le_max_left _ _, hM_b_pos, ?_⟩
    have hmG : MeasurableSet ({ω' : Ω_iid | uStar ω' ≤ Mu ∧ b₀ ω' ≤ M_b ∧ 1 ≤ E₀ ω'} : Set Ω_iid) :=
      (huStar_meas measurableSet_Iic).inter
        ((hb_meas measurableSet_Iic).inter (hE_meas measurableSet_Ici))
    rw [integral_indicator hmG, setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos hG_pos.ne' (measure_ne_top ν _)
  have hconv : ∀ u₀ : ℝ, c ≤ u₀ →
      ∀ᵐ ω ∂ν, Tendsto (fun n => |uFwd a c hc T b₀ E₀ n ω u₀ - uStar (T^[n] ω)|) atTop (𝓝 0) :=
    fun u₀ hu₀ => theorem1_part_i_convergence ha hc T hT hb_meas hE_meas huStar_meas
      hb_pos hE_nn hge hrec hE_pos_prob hu₀
  -- Measurability, integrability, and positivity of τ for the suspension flow.
  have hτ_pos_ae : ∀ᵐ ω ∂ν, 0 < τ ω := by
    have hEpos : ∀ᵐ ω ∂ν, 0 < E₀ ω := by
      have hmap := ν_iid_map_snd_zero μ_ε
      rw [ae_iff]
      have hsub : {ω : Ω_iid | ¬ 0 < E₀ ω} ⊆ (fun ω : Ω_iid => (ω 0).2) ⁻¹' Set.Iic 0 := by
        intro ω hω; dsimp [E₀, E₀_531] at hω
        have : max 0 (ω 0).2 ≤ 0 := not_lt.mp hω
        exact le_trans (le_max_right _ _) this
      have h0 : ν ((fun ω : Ω_iid => (ω 0).2) ⁻¹' Set.Iic 0) = 0 := by
        have hm_snd : Measurable (fun ω : Ω_iid => (ω 0).2) := measurable_snd.comp (measurable_pi_apply 0)
        rw [← Measure.map_apply hm_snd measurableSet_Iic, hmap]
        have : Set.Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} := by ext x; simp
        rw [this, ← ae_iff]; exact expMeasure_one_ae_pos
      exact measure_mono_null hsub h0
    filter_upwards [hEpos] with ω hω
    exact tau_pos ha hc (hb_pos ω) (le_max_left _ _) hω
  have hτ_meas : Measurable τ := tau_measurable ha hc hb_meas huC_meas hE_meas
  have hτ_int : Integrable τ ν := by
    refine (hE_int.const_mul (1 / (c * m))).mono' hτ_meas.aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    have hnn : 0 ≤ τ ω := tau_nonneg ha hc (b₀ ω) (uC ω) (E₀ ω)
    rw [Real.norm_of_nonneg hnn]
    calc τ ω ≤ E₀ ω / (c * b₀ ω) := tau_le ha hc (hb_pos ω) (le_max_left _ _) (hE_nn ω)
      _ ≤ E₀ ω / (c * m) := div_le_div_of_nonneg_left (hE_nn ω) (mul_pos hc hm_pos)
            (mul_le_mul_of_nonneg_left (hb_bd ω).1 (le_of_lt hc))
      _ = (1 / (c * m)) * E₀ ω := by ring
  have hτ_mean_pos : 0 < ∫ ω, τ ω ∂ν := by
    have hnn : 0 ≤ ∫ ω, τ ω ∂ν := integral_nonneg fun ω =>
      tau_nonneg ha hc (b₀ ω) (uC ω) (E₀ ω)
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hae0 : τ =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun ω => tau_nonneg ha hc (b₀ ω) (uC ω) (E₀ ω))
        hτ_int).mp h0.symm
      have hf : ∀ᵐ _ : Ω_iid ∂ν, False := by
        filter_upwards [hae0, hτ_pos_ae] with ω h1 h2; exact ne_of_gt h2 h1
      have : ν Set.univ = 0 := by simp [ae_iff] at hf
      simp [measure_univ] at this
    · exact hpos
  let τPos : Ω_iid → ℝ := fun ω => if 0 < τ ω then τ ω else 1
  have hτPos_eq : τPos =ᵐ[ν] τ := by
    filter_upwards [hτ_pos_ae] with ω hω; simp [τPos, hω]
  have hτPos_pos : ∀ ω, 0 < τPos ω := fun ω => by
    dsimp [τPos]; split_ifs with h <;> [exact h; norm_num]
  have hτPos_meas : Measurable τPos :=
    Measurable.ite (measurableSet_lt measurable_const hτ_meas) hτ_meas measurable_const
  have hτPos_int : Integrable τPos ν := hτ_int.congr hτPos_eq.symm
  have hsusp_prob : IsProbabilityMeasure (suspMeasure ν τ) :=
    suspMeasure_isProbabilityMeasure hτ_meas hτ_int
      (fun ω => tau_nonneg ha hc (b₀ ω) (uC ω) (E₀ ω)) hτ_mean_pos
  have hjump_ae : ∀ᵐ ω ∂ν, uC (T ω) = c + (uC ω - c) * Real.exp (-a * τPos ω) + 1 := by
    filter_upwards [hge, (hT.toMeasurePreserving.quasiMeasurePreserving.ae hge), hrec, hτPos_eq]
      with ω h1 h2 h3 h4
    have hu1 : uC ω = uStar ω := max_eq_right h1
    have hu2 : uC (T ω) = uStar (T ω) := max_eq_right h2
    dsimp [uStar] at hu1 hu2 h1 h2 h3 ⊢
    rw [hu1, hu2, h3, h4]
    dsimp [phi, τ]
    rw [hu1, flow_eq_exp_tau ha hc (hb_pos ω) h1 (hE_nn ω)]
  refine ⟨hge, hrec, hconv, hsusp_prob, ?_, ?_, ?_⟩
  · intro t ht
    have hmean_eq : ∫ ω, τPos ω ∂ν = ∫ ω, τ ω ∂ν := integral_congr_ae hτPos_eq
    have hsm_eq : suspMeasure ν τ = suspMeasure ν τPos := by
      unfold suspMeasure
      rw [hmean_eq]
      congr 1
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      constructor
      · have hm : MeasurableSet (underGraph τ \ underGraph τPos) :=
          (underGraph_measurableSet hτ_meas).diff (underGraph_measurableSet hτPos_meas)
        rw [Measure.prod_apply hm]
        refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr ?_
        filter_upwards [hτPos_eq] with ω hω
        have hem : Prod.mk ω ⁻¹' (underGraph τ \ underGraph τPos) = ∅ := by
          ext s; simp [underGraph, hω]
        rw [hem, measure_empty]; rfl
      · have hm : MeasurableSet (underGraph τPos \ underGraph τ) :=
          (underGraph_measurableSet hτPos_meas).diff (underGraph_measurableSet hτ_meas)
        rw [Measure.prod_apply hm]
        refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr ?_
        filter_upwards [hτPos_eq] with ω hω
        have hem : Prod.mk ω ⁻¹' (underGraph τPos \ underGraph τ) = ∅ := by
          ext s; simp [underGraph, hω]
        rw [hem, measure_empty]; rfl
    have hmpPos := suspFlowPos_measurePreserving T hT hτPos_meas hτPos_int hτPos_pos ht
    have hflow_ae : suspFlowPos T τ t =ᵐ[suspMeasure ν τPos] suspFlowPos T τPos t := by
      have hall : ∀ᵐ ω ∂ν, ∀ j : ℕ, τ (T^[j] ω) = τPos (T^[j] ω) := by
        rw [ae_all_iff]
        intro j
        exact (hT.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae hτPos_eq.symm
      have hbad : (suspMeasure ν τPos) {p : Ω_iid × ℝ | suspFlowPos T τ t p ≠ suspFlowPos T τPos t p} = 0 := by
        unfold suspMeasure
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply' (underGraph_measurableSet hτPos_meas)]
        have hsub : {p : Ω_iid × ℝ | suspFlowPos T τ t p ≠ suspFlowPos T τPos t p} ∩ underGraph τPos ⊆
            {p : Ω_iid × ℝ | ¬ ∀ j : ℕ, τ (T^[j] p.1) = τPos (T^[j] p.1)} ∩ underGraph τPos := by
          intro p ⟨hne, hug⟩
          refine ⟨fun hall_p => hne ?_, hug⟩
          have hsum_eq : ∀ k : ℕ, sumTauPos T τ k p.1 = sumTauPos T τPos k p.1 := fun k => by
            unfold sumTauPos birkhoffSum
            exact Finset.sum_congr rfl fun j _ => hall_p j
          have h1 : ∀ k : ℕ, (sumTauPos T τ k p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τ (k + 1) p.1) ↔
              (sumTauPos T τPos k p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τPos (k + 1) p.1) := by
            intro k; simp only [hsum_eq]
          unfold suspFlowPos suspBranch
          by_cases hex : ∃ k : ℕ, sumTauPos T τPos k p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τPos (k + 1) p.1
          · have hex' : ∃ k : ℕ, sumTauPos T τ k p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τ (k + 1) p.1 := by
              simpa only [h1] using hex
            rw [dite_eq_left hex', dite_eq_left hex]
            have hch_eq : Classical.choose hex' = Classical.choose hex := by
              have hspec1 := (h1 (Classical.choose hex')).mp (Classical.choose_spec hex')
              have hspec2 := Classical.choose_spec hex
              have hmono : ∀ a b : ℕ, a ≤ b → sumTauPos T τPos a p.1 ≤ sumTauPos T τPos b p.1 := by
                intro a b hab; induction hab with
                | refl => exact le_rfl
                | @step m _ ih => rw [sumTauPos_succ]; linarith [hτPos_pos (T^[m] p.1)]
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · linarith [hmono (Classical.choose hex' + 1) (Classical.choose hex) hlt, hspec1.2, hspec2.1]
              · linarith [hmono (Classical.choose hex + 1) (Classical.choose hex') hgt, hspec2.2, hspec1.1]
            rw [hch_eq, hsum_eq]
          · have hex' : ¬ ∃ k : ℕ, sumTauPos T τ k p.1 ≤ p.2 + t ∧ p.2 + t < sumTauPos T τ (k + 1) p.1 := by
              simpa only [h1] using hex
            rw [dite_eq_right hex', dite_eq_right hex]
        have hm1 : MeasurableSet {ω : Ω_iid | ¬ ∀ j : ℕ, τ (T^[j] ω) = τPos (T^[j] ω)} := by
          have heq : {ω : Ω_iid | ∀ j : ℕ, τ (T^[j] ω) = τPos (T^[j] ω)} =
              ⋂ j : ℕ, {ω : Ω_iid | τ (T^[j] ω) = τPos (T^[j] ω)} := by ext ω; simp
          change MeasurableSet ({ω : Ω_iid | ∀ j : ℕ, τ (T^[j] ω) = τPos (T^[j] ω)})ᶜ
          rw [heq]
          exact (MeasurableSet.iInter fun j =>
            measurableSet_eq_fun (hτ_meas.comp (T.measurable.iterate j))
              (hτPos_meas.comp (T.measurable.iterate j))).compl
        have hm : MeasurableSet ({p : Ω_iid × ℝ | ¬ ∀ j : ℕ, τ (T^[j] p.1) = τPos (T^[j] p.1)} ∩ underGraph τPos) :=
          (hm1.preimage measurable_fst).inter (underGraph_measurableSet hτPos_meas)
        have hnull_bad : (ν.prod volume)
            ({p : Ω_iid × ℝ | ¬ ∀ j : ℕ, τ (T^[j] p.1) = τPos (T^[j] p.1)} ∩ underGraph τPos) = 0 := by
          rw [Measure.prod_apply hm]
          refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr ?_
          filter_upwards [hall] with ω hω
          have hem : Prod.mk ω ⁻¹' ({p : Ω_iid × ℝ | ¬ ∀ j : ℕ, τ (T^[j] p.1) = τPos (T^[j] p.1)} ∩ underGraph τPos) = ∅ := by
            ext s; simp [hω]
          rw [hem, measure_empty]; rfl
        have h0 := measure_mono_null hsub hnull_bad
        rw [h0, mul_zero]
      rw [Filter.EventuallyEq, ae_iff]
      exact hbad
    rw [hsm_eq]
    have hmpPos' : MeasurePreserving (suspFlowPos T τ t) (suspMeasure ν τPos) (suspMeasure ν τPos) :=
      ⟨suspFlowPos_measurable T hτ_meas (fun ω => tau_nonneg ha hc (b₀ ω) (uC ω) (E₀ ω)) t, by
        rw [Measure.map_congr hflow_ae]; exact hmpPos.map_eq⟩
    exact hmpPos'
  · have hτ_all_neg : ∀ᵐ ω ∂ν, ∀ j : ℕ, τ (T.symm^[j] ω) = τPos (T.symm^[j] ω) := by
      rw [ae_all_iff]
      intro j
      exact ((ergodic_symm hT).toMeasurePreserving.iterate j).quasiMeasurePreserving.ae hτPos_eq.symm
    have hSneg_eq : ∀ᵐ ω ∂ν, ∀ k : ℕ, sumTauNeg T τ k ω = sumTauNeg T τPos k ω := by
      filter_upwards [hτ_all_neg] with ω hω k
      unfold sumTauNeg birkhoffSum
      refine Finset.sum_congr rfl fun j _ => ?_
      change τ (T.symm (T.symm^[j] ω)) = τPos (T.symm (T.symm^[j] ω))
      rw [← Function.iterate_succ_apply' T.symm j ω, hω (j + 1)]
    have hSneg_top : ∀ᵐ ω ∂ν, Tendsto (fun k => sumTauNeg T τPos k ω) atTop atTop := by
      have hτ'_meas : Measurable (fun w => τPos (T.symm w)) := hτPos_meas.comp T.symm.measurable
      have hτ'_int : Integrable (fun w => τPos (T.symm w)) ν :=
        (ergodic_symm hT).toMeasurePreserving.integrable_comp_of_integrable hτPos_int
      have hτ'_pos : 0 < ∫ ω, τPos (T.symm ω) ∂ν := by
        rw [(ergodic_symm hT).toMeasurePreserving.integral_comp' τPos, integral_congr_ae hτPos_eq]
        exact hτ_mean_pos
      exact ergodic_birkhoffSum_tendsto_atTop (ergodic_symm hT) hτ'_meas hτ'_int hτ'_pos
    have hjump_all : ∀ᵐ ω ∂ν, ∀ j : ℕ,
        uC (T (T.symm^[j] ω)) = c + (uC (T.symm^[j] ω) - c) * Real.exp (-a * τPos (T.symm^[j] ω)) + 1 := by
      rw [ae_all_iff]
      intro j
      exact ((ergodic_symm hT).toMeasurePreserving.iterate j).quasiMeasurePreserving.ae hjump_ae
    let R_seq : ℕ → Ω_iid → ℝ := fun n ω => (uC (T.symm^[n] ω) - c) * Real.exp (-a * sumTauNeg T τPos n ω)
    have htel : ∀ᵐ ω ∂ν, ∀ n : ℕ,
        (uC ω - c) - ∑ k ∈ Finset.range n, Real.exp (-a * sumTauNeg T τPos k ω) = R_seq n ω := by
      filter_upwards [hjump_all] with ω hω n
      induction n with
      | zero => simp [R_seq, sumTauNeg_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hj := hω (n + 1)
        have hcancel : T (T.symm^[n + 1] ω) = T.symm^[n] ω := by
          rw [Function.iterate_succ_apply', T.apply_symm_apply]
        rw [hcancel] at hj
        have hstep : R_seq n ω - Real.exp (-a * sumTauNeg T τPos n ω) = R_seq (n + 1) ω := by
          dsimp [R_seq]
          rw [hj, sumTauNeg_succ]
          have hrew : (c + (uC (T.symm^[n + 1] ω) - c) *
                Real.exp (-a * τPos (T.symm^[n + 1] ω)) + 1 - c) =
              (uC (T.symm^[n + 1] ω) - c) *
                Real.exp (-a * τPos (T.symm^[n + 1] ω)) + 1 := by ring
          rw [hrew, add_mul, one_mul, mul_assoc, ← Real.exp_add]
          have hexp : -a * τPos (T.symm^[n + 1] ω) + -a * sumTauNeg T τPos n ω =
              -a * (sumTauNeg T τPos n ω + τPos (T.symm^[n + 1] ω)) := by ring
          have hiter : T.symm^[n] (T.symm ω) = T.symm^[n + 1] ω := (Function.iterate_succ_apply T.symm n ω).symm
          rw [hexp, hiter]; ring
        linarith
    have hpick : ∀ j : ℕ, ∃ n : ℕ, ν {ω | (1 / 2 : ℝ) ^ j < R_seq n ω} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      intro j
      have hε : 0 < (1 / 2 : ℝ) ^ j := by positivity
      have htail_u : Tendsto (fun K : ℕ => ν {ω | (K : ℝ) < uC ω - c}) atTop (𝓝 0) := by
        let U : ℕ → Set Ω_iid := fun K => {ω | (K : ℝ) < uC ω - c}
        have hanti : Antitone U := fun i j hij ω hω => by
          dsimp [U] at hω ⊢
          have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
          linarith
        have hinter : (⋂ K : ℕ, U K) = ∅ := by
          ext ω; simp only [Set.mem_iInter, U, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
          exact exists_nat_ge (uC ω - c)
        have h := tendsto_measure_iInter_atTop (μ := ν) (s := U)
          (fun K => (measurableSet_lt (measurable_const (a := (K : ℝ)))
            (huC_meas.sub (measurable_const (a := c)))).nullMeasurableSet)
          hanti ⟨0, measure_ne_top ν (U 0)⟩
        rw [hinter, measure_empty] at h; exact h
      have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
      obtain ⟨K, hK⟩ := (htail_u.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hhalf_pos))).exists
      have htail_S : Tendsto (fun n : ℕ =>
          ν {ω | (1 / 2 : ℝ) ^ j < (K : ℝ) * Real.exp (-a * sumTauNeg T τPos n ω)}) atTop (𝓝 0) := by
        have hX_meas : ∀ n : ℕ, Measurable (fun ω => (K : ℝ) * Real.exp (-a * sumTauNeg T τPos n ω)) :=
          fun n => measurable_const.mul (Real.continuous_exp.measurable.comp
            ((sumTauNeg_measurable T hτPos_meas n).const_mul (-a)))
        have hX_lim : ∀ᵐ ω ∂ν, Tendsto (fun n => (K : ℝ) * Real.exp (-a * sumTauNeg T τPos n ω)) atTop (𝓝 0) := by
          filter_upwards [hSneg_top] with ω hω
          have h1 := hω.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
          have h2 := Real.tendsto_exp_atBot.comp h1
          have h3 := h2.const_mul (K : ℝ)
          rw [mul_zero] at h3; exact h3
        exact tendsto_measure_gt_of_ae_tendsto_zero
          (X := fun n ω => (K : ℝ) * Real.exp (-a * sumTauNeg T τPos n ω)) hX_meas hX_lim hε
      obtain ⟨n, hn⟩ := (htail_S.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hhalf_pos))).exists
      refine ⟨n, ?_⟩
      have hsub : {ω | (1 / 2 : ℝ) ^ j < R_seq n ω} ⊆
          {ω | (K : ℝ) < uC (T.symm^[n] ω) - c} ∪
          {ω | (1 / 2 : ℝ) ^ j < (K : ℝ) * Real.exp (-a * sumTauNeg T τPos n ω)} := by
        intro ω hω
        by_cases h1 : (K : ℝ) < uC (T.symm^[n] ω) - c
        · exact Or.inl h1
        · right; push Not at h1
          exact lt_of_lt_of_le hω (mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _)))
      have hstat : ν {ω | (K : ℝ) < uC (T.symm^[n] ω) - c} = ν {ω | (K : ℝ) < uC ω - c} :=
        ((ergodic_symm hT).toMeasurePreserving.iterate n).measure_preimage
          (s := {ω | (K : ℝ) < uC ω - c})
          (measurableSet_lt (measurable_const (a := (K : ℝ)))
            (huC_meas.sub (measurable_const (a := c)))).nullMeasurableSet
      calc ν {ω | (1 / 2 : ℝ) ^ j < R_seq n ω}
          ≤ ν {ω | (K : ℝ) < uC (T.symm^[n] ω) - c} +
            ν {ω | (1 / 2 : ℝ) ^ j < (K : ℝ) * Real.exp (-a * sumTauNeg T τPos n ω)} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = ν {ω | (K : ℝ) < uC ω - c} +
            ν {ω | (1 / 2 : ℝ) ^ j < (K : ℝ) * Real.exp (-a * sumTauNeg T τPos n ω)} := by rw [hstat]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) :=
            add_le_add (le_of_lt hK) (le_of_lt hn)
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    choose nseq hnseq using hpick
    have htsum_ne_top : ∑' j : ℕ, ν {ω | (1 / 2 : ℝ) ^ j < R_seq (nseq j) ω} ≠ ⊤ := by
      have hle := tsum_le_tsum hnseq
      have hfin : ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hfin hle
    have hbc : ∀ᵐ ω ∂ν, ∀ᶠ j : ℕ in atTop, R_seq (nseq j) ω ≤ (1 / 2 : ℝ) ^ j := by
      have h0 := measure_limsup_atTop_eq_zero htsum_ne_top
      have hae : ∀ᵐ ω ∂ν, ω ∉ limsup (fun j => {ω | (1 / 2 : ℝ) ^ j < R_seq (nseq j) ω}) atTop := by
        rw [ae_iff]; simpa using h0
      filter_upwards [hae] with ω hω
      rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
      filter_upwards [hω] with j hj
      exact le_of_not_gt hj
    filter_upwards [htel, hbc, hSneg_eq] with ω htelω hω hSeq s _
    have hR_sub : Tendsto (fun j : ℕ => R_seq (nseq j) ω) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun j =>
          mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (le_of_lt (Real.exp_pos _)))
        hω (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    let P : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, Real.exp (-a * sumTauNeg T τPos k ω)
    have hP_mono : Monotone P := fun i j hij =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
        fun _ _ _ => le_of_lt (Real.exp_pos _)
    have hP_le : ∀ n : ℕ, P n ≤ uC ω - c := fun n => by
      have hRnn : 0 ≤ R_seq n ω := mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (le_of_lt (Real.exp_pos _))
      linarith [htelω n]
    have hP_bdd : BddAbove (range P) := ⟨uC ω - c, by rintro _ ⟨n, rfl⟩; exact hP_le n⟩
    have hP_tend : Tendsto P atTop (𝓝 (⨆ n, P n)) := tendsto_atTop_ciSup hP_mono hP_bdd
    have hsup_ge : uC ω - c ≤ ⨆ n, P n := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨j, hj⟩ := (hR_sub.eventually (Iio_mem_nhds hε)).exists
      have h1 : uC ω - c - ε < P (nseq j) := by linarith [htelω (nseq j)]
      have h2 : P (nseq j) ≤ ⨆ n, P n := le_ciSup hP_bdd (nseq j)
      linarith
    have hsup_eq : ⨆ n, P n = uC ω - c := le_antisymm (ciSup_le hP_le) hsup_ge
    rw [hsup_eq] at hP_tend
    have heq_fn : (fun n : ℕ => c + ∑ k ∈ Finset.range n, Real.exp (-a * (s + sumTauNeg T τ k ω))) =
        (fun n : ℕ => c + P n * Real.exp (-a * s)) := by
      funext n; congr 1; dsimp [P]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hSeq k, ← Real.exp_add]; congr 1; ring
    rw [heq_fn]
    exact tendsto_const_nhds.add (hP_tend.mul_const (Real.exp (-a * s)))
  · intro k ω
    exact eq18_intensity_time_change ha hc T hb_pos (fun _ => le_max_left _ _) hE_nn k ω

/-- Section 5.3.1, subcritical regime (`a * ∫ (1/b₀) < 1`):
from every starting value `u₀`, `uFwd → +∞` a.s. and no finite measurable stationary
solution exists for the event-time recursion. -/
theorem section531_subcritical
    (μ_ε : Measure ℝ) [IsProbabilityMeasure μ_ε]
    {R : ℝ} (hR : 0 ≤ R) {g₀ : ℝ → ℝ} (hg : Continuous g₀)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hsub : a * ∫ ω, 1 / b₀_531 R g₀ ω ∂(ν_iid μ_ε) < 1) :
    let T := shiftEquiv (ℝ × ℝ)
    let ν := ν_iid μ_ε
    let b₀ := b₀_531 R g₀
    let E₀ := E₀_531
    (∀ u₀ : ℝ, ∀ᵐ ω ∂ν, Tendsto (fun n => uFwd a c hc T b₀ E₀ n ω u₀) atTop atTop) ∧
    (¬ ∃ v : Ω_iid → ℝ, Measurable v ∧
      (∀ᵐ ω ∂ν, v (T ω) = phi a c hc (b₀ ω) (v ω) (E₀ ω))) := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  intro T ν b₀ E₀
  have hT : Ergodic T ν := infinitePi_shift_ergodic (μ_ε.prod (expMeasure (1 : ℝ)))
  have hb_meas : Measurable b₀ := b₀_531_measurable hg
  have hE_meas : Measurable E₀ := E₀_531_measurable
  have hb_pos : ∀ ω, 0 < b₀ ω := b₀_531_pos R g₀
  have hE_nn : ∀ ω, 0 ≤ E₀ ω := E₀_531_nonneg
  obtain ⟨m, _, hm_pos, hb_bd⟩ := b₀_531_bounds hR hg
  have ⟨hE_int, hE_mean1⟩ := E₀_531_mean_eq_one μ_ε
  have hEb_int : Integrable (fun ω => E₀ ω / b₀ ω) ν := by
    refine (hE_int.const_mul (1 / m)).mono' (hE_meas.div hb_meas).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (div_nonneg (hE_nn ω) (le_of_lt (hb_pos ω))), div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hm_pos (hb_bd ω).1) (hE_nn ω)
  have hEb_mean : ∫ ω, E₀ ω / b₀ ω ∂ν = ∫ ω, 1 / b₀ ω ∂ν := by
    have hind : IndepFun (fun ω => 1 / b₀ ω) E₀ ν :=
      (E₀_531_indep_b₀_531 μ_ε hg).comp (measurable_const.div measurable_id) measurable_id
    have heq : (fun ω => E₀ ω / b₀ ω) = (fun ω => (1 / b₀ ω) * E₀ ω) := by funext ω; ring
    rw [heq, hind.integral_fun_mul_eq_mul_integral
      (measurable_const.div hb_meas).aestronglyMeasurable hE_meas.aestronglyMeasurable,
      hE_mean1, mul_one]
  have hξ_int : Integrable (fun ω => 1 - a * E₀ ω / b₀ ω) ν := by
    have heq : (fun ω => 1 - a * E₀ ω / b₀ ω) = (fun ω => 1 - a * (E₀ ω / b₀ ω)) := by
      funext ω; ring
    rw [heq]; exact (integrable_const 1).sub (hEb_int.const_mul a)
  have hξ_mean : ∫ ω, (1 - a * E₀ ω / b₀ ω) ∂ν = 1 - a * ∫ ω, 1 / b₀ ω ∂ν := by
    have heq : (fun ω => 1 - a * E₀ ω / b₀ ω) = (fun ω => 1 - a * (E₀ ω / b₀ ω)) := by
      funext ω; ring
    rw [heq, integral_sub (integrable_const 1) (hEb_int.const_mul a),
      integral_const, probReal_univ, one_smul, integral_const_mul, hEb_mean]
  exact theorem1_part_ii_transient ha hc T hT hb_meas hE_meas hb_pos hE_nn hξ_int hξ_mean hsub

/-- Concrete non-vacuity witness for `section531_supercritical` with genuine `Exp(1)` marks:
`μ_ε = dirac 0`, `R = 0`, `g₀ = id`, `c = 1`, `a = 2`. -/
theorem section531_nonvacuous :
    let T := shiftEquiv (ℝ × ℝ)
    let ν := ν_iid (Measure.dirac (0 : ℝ))
    let b₀ := b₀_531 0 id
    let E₀ := E₀_531
    let uStar : Ω_iid → ℝ := fun ω => ⨆ n : ℕ, uBack 2 1 zero_lt_one T b₀ E₀ n ω
    (∀ᵐ ω ∂ν, (1 : ℝ) ≤ uStar ω) ∧
    (∀ᵐ ω ∂ν, uStar (T ω) = phi 2 1 zero_lt_one (b₀ ω) (uStar ω) (E₀ ω)) := by
  have hb_eq : ∀ ω : Ω_iid, b₀_531 0 id ω = 1 := fun ω => by
    have hX : X₀_531 0 ω = 0 := by
      have := abs_le.mp (X₀_531_abs_le (le_refl 0) ω)
      linarith
    simp [b₀_531, hX]
  have hsuper : (1 : ℝ) < 2 * ∫ ω, 1 / b₀_531 0 id ω ∂(ν_iid (Measure.dirac (0 : ℝ))) := by
    simp [hb_eq]
  have h := section531_supercritical (Measure.dirac (0 : ℝ)) (le_refl 0) continuous_id
    (by norm_num : (0 : ℝ) < 2) zero_lt_one hsuper
  exact ⟨h.1, h.2.1⟩

end Section531

#print axioms infinitePi_shift_ergodic
#print axioms section531_supercritical
#print axioms section531_subcritical
#print axioms section531_nonvacuous
