import Mathlib

set_option autoImplicit false

/-!
# Wave 39 — Law IV (Theorem CAP) Standalone Lean 4 Core (`LawIVCapCore`)

Standalone, zero-sorry Lean 4 formalization closing Carbon finding **F-05**:
- **(i) CAP.0 algebraic 5-slack identity, optimal execution rate, and `V_inf = 2k` floor:**
  - `psi_amgm_identity`, `psi_le_m_gfun`, `psi_eq_m_gfun_iff`, `psi_neg_le`, `psi_zero_lt`,
    `psi_le_zero_of_V_le_two_k`
  - `engel_cauchy_schwarz` (arbitrary `Fintype` of insiders with `T_i > 0`)
  - `cap0_five_slack_identity` (exact 5-slack decomposition: budget + CS + Engel + AM-GM + surplus)
  - `cap0_five_slack_nonneg`, `cap0_floor_of_five_slack`, `cap0_decoupled_cost_floor_gap`
  - `optimal_capacity_to_slope_ratio`, `cap0_V_inf_two_k_floor`, `cap0_a_zero_closed_form_floor`
- **(ii) Envelope `Phi(V)` peak / critical collapse point `v_crit` and strict monotonicity:**
  - `PhiTilde_hasDerivAt`, `vcrit_root_eq`, `vcrit_cube_eq`, `vcrit_mem_Ioo`
  - `Phi_strictMonoOn_left` on `[2k, vcrit]` and `Phi_strictAntiOn_right` on `[vcrit, Sig/(2a)]`
  - `Phi_le_Fc`, `Phi_lt_Fc_of_ne`, `Fc_pos`, `no_informative_profile_of_F_gt_Fc`
  - `Phi_nonpos_of_noninformative`, `Phi_zero_strictMonoOn`
- **(iii) Symmetric `N`-player root `h_N(V) = 0` (CAP.1–CAP.5), limit `V_N → 2k`, and Witness 5:**
  - `hN_strictMonoOn`, `hN_two_k_neg`, `hN_Vmax_pos`, `hN_existsUnique_root` (CAP.1)
  - `hN_strictMono_N`, `V_N_strictAnti_N`, `V_N_tendsto_two_k`
  - `cap1_prime_symmetry` (CAP.1′)
  - `cap2_equilibrium_profit_eq_Phi_div_N` (CAP.2)
  - `cap3_monopoly_eq_vcrit` (CAP.3)
  - `cap4_free_entry_exact_attainment_iff` (CAP.4)
  - `cap5_closed_form_a_zero` (CAP.5)
  - Exact Witness 5 (`Sig = 1, a = 3/10, sz = 1, k = 1/20, f = 1/5`) semantic witnesses

This module is standalone inside `wave39-lean-law4-cap/` and does NOT modify `lean/`.
Continuous-time stochastic premises (Fujisaki–Kallianpur–Kunita filtering representation,
Itô localization for `E[c_t^2] = σ_z^2(Σ - 2aV)`, HJB verification over adapted `L^2`
controls) remain explicitly documented as hypotheses rather than axioms.
-/

namespace Wave39LawIVCapCore

open Set Filter Topology BigOperators

noncomputable section

/-! ## Core definitions (CAP.0–CAP.5) -/

/-- `c(V) = σ_z √(Σ − 2aV)`. -/
def cfun (Sig a sz V : ℝ) : ℝ := sz * Real.sqrt (Sig - 2 * a * V)

/-- `g(V) = 1 − √(2k/V)`. -/
def gfun (k V : ℝ) : ℝ := 1 - Real.sqrt (2 * k / V)

/-- Envelope `Φ(V) = c(V) g(V) = σ_z √(Σ − 2aV) (1 − √(2k/V))`. -/
def Phi (Sig a sz k V : ℝ) : ℝ := cfun Sig a sz V * gfun k V

/-- Transformed envelope `Φ̃(w) = Φ(w^2) = σ_z √(Σ − 2aw^2) (1 − √(2k)/w)`. -/
def PhiTilde (Sig a sz k w : ℝ) : ℝ :=
  sz * Real.sqrt (Sig - 2 * a * w ^ 2) * (1 - Real.sqrt (2 * k) / w)

/-- `q(V) = (Σ − 2aV) / V`. -/
def qfun (Sig a V : ℝ) : ℝ := (Sig - 2 * a * V) / V

/-- Upper variance boundary `V_max = Σ / (2a)` (for `a > 0`). -/
def Vmax (Sig a : ℝ) : ℝ := Sig / (2 * a)

/-- Cost-minimized flow profit bound `ψ(m, V, T) = m − m^2/(2TV) − kT`. -/
def psi (m V T k : ℝ) : ℝ := m - m ^ 2 / (2 * T * V) - k * T

/-- AM–GM optimal capacity `T_opt(m, V, k) = m / √(2kV)`. -/
def Topt (m V k : ℝ) : ℝ := m / Real.sqrt (2 * k * V)

/-- Closed-form floor for `a = 0`: `v*(F) = 2k / (1 − F / (σ_z √Σ))^2`. -/
def vStarZero (F Sig sz k : ℝ) : ℝ :=
  2 * k / (1 - F / (sz * Real.sqrt Sig)) ^ 2

/-- Critical root `w_c = (Σ √(2k) / (2a))^(1/3)`. -/
def wcrit (Sig a k : ℝ) : ℝ :=
  (Sig * Real.sqrt (2 * k) / (2 * a)) ^ ((1 : ℝ) / 3)

/-- Critical collapse / monopoly variance `v_crit = w_c^2`. -/
def vcrit (Sig a k : ℝ) : ℝ := (wcrit Sig a k) ^ 2

/-- Symmetric `N`-player equilibrium equation function `h_N(V)`. -/
def hN (Sig a k N V : ℝ) : ℝ :=
  Real.sqrt (V / (2 * k)) - 1 - qfun Sig a V / (2 * (N * a + (N - 1) * qfun Sig a V))

/-- Bundle of standing parameter hypotheses in the informative regime `Σ > 4ak`. -/
structure CapParams (Sig a sz k : ℝ) : Prop where
  ha : 0 < a
  hsz : 0 < sz
  hk : 0 < k
  hSig : 4 * a * k < Sig

theorem CapParams.Sig_pos {Sig a sz k : ℝ} (h : CapParams Sig a sz k) : 0 < Sig := by
  nlinarith [h.ha, h.hk, h.hSig]

theorem CapParams.two_k_lt_Vmax {Sig a sz k : ℝ} (h : CapParams Sig a sz k) :
    2 * k < Vmax Sig a := by
  unfold Vmax
  rw [lt_div_iff₀ (by linarith [h.ha])]
  linarith [h.hSig]

/-! ## Part (i): Algebraic 5-slack identity of CAP.0, optimal execution rate, and `V_inf = 2k` floor -/

/-- Exact AM–GM square-completion identity for `ψ(m, V, T)`:
`m * g(V) − ψ(m, V, T) = (√k * T − m / √(2V))^2 / T`. -/
theorem psi_amgm_identity {m V T k : ℝ} (hV : 0 < V) (hT : 0 < T) (hk : 0 < k) :
    m * gfun k V - psi m V T k =
      (Real.sqrt k * T - m / Real.sqrt (2 * V)) ^ 2 / T := by
  unfold gfun psi
  have h2k : 0 ≤ 2 * k := by linarith
  have h2V : 0 < 2 * V := by linarith
  have hsqk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have hsq2V : Real.sqrt (2 * V) ^ 2 = 2 * V := Real.sq_sqrt h2V.le
  have hprod : Real.sqrt k / Real.sqrt (2 * V) = Real.sqrt (2 * k / V) / 2 := by
    have h1 : Real.sqrt k / Real.sqrt (2 * V) = Real.sqrt (k / (2 * V)) :=
      (Real.sqrt_div hk.le (2 * V)).symm
    have h2 : k / (2 * V) = (2 * k / V) / 4 := by field_simp; ring
    rw [h1, h2, Real.sqrt_div (div_nonneg h2k hV.le) 4]
    have h4 : Real.sqrt 4 = 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
  have hsq_exp : (Real.sqrt k * T - m / Real.sqrt (2 * V)) ^ 2 / T =
      k * T - 2 * m * T * (Real.sqrt k / Real.sqrt (2 * V)) / T + m ^ 2 / (2 * T * V) := by
    have hne : Real.sqrt (2 * V) ≠ 0 := (Real.sqrt_pos.mpr h2V).ne'
    have hneT : T ≠ 0 := hT.ne'
    have h1 : (Real.sqrt k * T - m / Real.sqrt (2 * V)) ^ 2 =
        Real.sqrt k ^ 2 * T ^ 2 - 2 * m * T * (Real.sqrt k / Real.sqrt (2 * V)) +
          m ^ 2 / Real.sqrt (2 * V) ^ 2 := by
      field_simp [hne]; ring
    rw [h1, hsqk, hsq2V]
    field_simp [hneT, h2V.ne']
  rw [hsq_exp, hprod]
  have hneT : T ≠ 0 := hT.ne'
  field_simp
  ring

/-- Upper bound `ψ(m, V, T) ≤ m * g(V)` for all `m ∈ ℝ`, `V, T, k > 0`. -/
theorem psi_le_m_gfun {m V T k : ℝ} (hV : 0 < V) (hT : 0 < T) (hk : 0 < k) :
    psi m V T k ≤ m * gfun k V := by
  have hid := psi_amgm_identity (m := m) hV hT hk
  have hnn : 0 ≤ (Real.sqrt k * T - m / Real.sqrt (2 * V)) ^ 2 / T :=
    div_nonneg (sq_nonneg _) hT.le
  linarith

/-- Unique AM–GM attainment characterization for `m > 0`:
`ψ(m, V, T) = m * g(V) ↔ T = T_opt(m, V, k) = m / √(2kV)`. -/
theorem psi_eq_m_gfun_iff {m V T k : ℝ} (hm : 0 < m) (hV : 0 < V) (hT : 0 < T) (hk : 0 < k) :
    psi m V T k = m * gfun k V ↔ T = Topt m V k := by
  have hid := psi_amgm_identity (m := m) hV hT hk
  unfold Topt
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hsq2V_pos : 0 < Real.sqrt (2 * V) := Real.sqrt_pos.mpr (by linarith)
  have hmul : Real.sqrt k * Real.sqrt (2 * V) = Real.sqrt (2 * k * V) := by
    rw [← Real.sqrt_mul hk.le]
    ring_nf
  constructor
  · intro heq
    have hzero : (Real.sqrt k * T - m / Real.sqrt (2 * V)) ^ 2 / T = 0 := by linarith
    have hsq0 : (Real.sqrt k * T - m / Real.sqrt (2 * V)) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right hT.ne'
    have hlin : Real.sqrt k * T = m / Real.sqrt (2 * V) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [← hmul]
    field_simp [hsqk_pos.ne', hsq2V_pos.ne'] at hlin ⊢
    linarith
  · intro hTeq
    have hlin : Real.sqrt k * T = m / Real.sqrt (2 * V) := by
      rw [hTeq, ← hmul]
      field_simp [hsqk_pos.ne', hsq2V_pos.ne']
    have hzero : (Real.sqrt k * T - m / Real.sqrt (2 * V)) ^ 2 / T = 0 := by
      rw [hlin, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div]
    linarith

/-- For `m < 0`, `ψ(m, V, T) ≤ m * (1 + √(2k/V)) < m < 0`. -/
theorem psi_neg_le {m V T k : ℝ} (hm : m < 0) (hV : 0 < V) (hT : 0 < T) (hk : 0 < k) :
    psi m V T k ≤ m * (1 + Real.sqrt (2 * k / V)) ∧
      m * (1 + Real.sqrt (2 * k / V)) < m ∧ m < 0 := by
  have hpos_m : 0 < -m := by linarith
  have h1 := psi_le_m_gfun (m := -m) hV hT hk
  have h1' : -m - m ^ 2 / (2 * T * V) - k * T ≤ -m * (1 - Real.sqrt (2 * k / V)) := by
    unfold psi gfun at h1
    simpa [neg_sq] using h1
  unfold psi
  have hsq_pos : 0 < Real.sqrt (2 * k / V) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨?_, ?_, hm⟩
  · linarith
  · nlinarith

/-- For `m = 0`, `ψ(0, V, T) = -kT < 0`. -/
theorem psi_zero_lt {V T k : ℝ} (hT : 0 < T) (hk : 0 < k) :
    psi 0 V T k = -k * T ∧ psi 0 V T k < 0 := by
  have heq : psi 0 V T k = -k * T := by unfold psi; ring
  exact ⟨heq, by rw [heq]; nlinarith⟩

/-- If `m ≥ 0` and `0 < V ≤ 2k`, then `ψ(m, V, T) ≤ 0`. -/
theorem psi_le_zero_of_V_le_two_k {m V T k : ℝ} (hm : 0 ≤ m) (hV : 0 < V)
    (hVle : V ≤ 2 * k) (hT : 0 < T) (hk : 0 < k) :
    psi m V T k ≤ 0 := by
  have h1 := psi_le_m_gfun (m := m) hV hT hk
  have hratio : 1 ≤ 2 * k / V := by
    rw [le_div_iff₀ hV]
    linarith
  have hsq : 1 ≤ Real.sqrt (2 * k / V) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (2 * k / V) := Real.sqrt_le_sqrt hratio
  have hg : gfun k V ≤ 0 := by unfold gfun; linarith
  have hmg : m * gfun k V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm hg
  linarith

/-- Engel's form of Cauchy–Schwarz for proportional capacity allocation:
`(∑ m_i)^2 / (∑ T_i) ≤ ∑ (m_i^2 / T_i)` for any finite set of insiders with `T_i > 0`. -/
theorem engel_cauchy_schwarz {ι : Type*} (s : Finset ι) (m T : ι → ℝ)
    (hT : ∀ i ∈ s, 0 < T i) :
    (∑ i ∈ s, m i) ^ 2 ≤ (∑ i ∈ s, T i) * (∑ i ∈ s, m i ^ 2 / T i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (T i))
    (fun i => m i / Real.sqrt (T i))
  have hlhs : ∑ i ∈ s, Real.sqrt (T i) * (m i / Real.sqrt (T i)) = ∑ i ∈ s, m i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : Real.sqrt (T i) ≠ 0 := (Real.sqrt_pos.mpr (hT i hi)).ne'
    field_simp [hne]
  have hrhs1 : ∑ i ∈ s, Real.sqrt (T i) ^ 2 = ∑ i ∈ s, T i := by
    refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hT i hi).le
  have hrhs2 : ∑ i ∈ s, (m i / Real.sqrt (T i)) ^ 2 = ∑ i ∈ s, m i ^ 2 / T i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [div_pow, Real.sq_sqrt (hT i hi).le]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- **Exact algebraic 5-slack identity of CAP.0.**
For any finite set of insiders `s` with capacities `T_i > 0` (`T = ∑ T_i > 0`),
flow–error covariances `m_i` (`m = ∑ m_i`), flow second moments `q_i = E[x_i^2]`,
net profit `Π = ∑ (m_i - q_i / (2 T_i)) - k T`, and fixed cost `F`, the envelope gap decomposes
into five explicit slacks:
1. Budget slack: `g(V) * (c(V) - m)`
2. Flow–error Cauchy–Schwarz slack: `∑ (q_i - m_i^2 / V) / (2 T_i)`
3. Engel proportional-allocation slack: `(∑ m_i^2 / T_i - m^2 / T) / (2 V)`
4. AM–GM capacity slack: `(√k * T - m / √(2 V))^2 / T`
5. Fixed-cost surplus slack: `Π - F`. -/
theorem cap0_five_slack_identity {ι : Type*} (s : Finset ι)
    (m q T : ι → ℝ) (Sig a sz k V F : ℝ)
    (hV : 0 < V) (hk : 0 < k) (hTsum : 0 < ∑ i ∈ s, T i) :
    let mTot := ∑ i ∈ s, m i
    let Ttot := ∑ i ∈ s, T i
    let Pi := ∑ i ∈ s, (m i - q i / (2 * T i)) - k * Ttot
    Phi Sig a sz k V - F =
      gfun k V * (cfun Sig a sz V - mTot)
      + (∑ i ∈ s, (q i - m i ^ 2 / V) / (2 * T i))
      + ((∑ i ∈ s, m i ^ 2 / T i) - mTot ^ 2 / Ttot) / (2 * V)
      + (Real.sqrt k * Ttot - mTot / Real.sqrt (2 * V)) ^ 2 / Ttot
      + (Pi - F) := by
  intro mTot Ttot Pi
  have hamgm : mTot * gfun k V - psi mTot V Ttot k =
      (Real.sqrt k * Ttot - mTot / Real.sqrt (2 * V)) ^ 2 / Ttot :=
    psi_amgm_identity (m := mTot) hV hTsum hk
  have hsum_split :
      (∑ i ∈ s, (q i - m i ^ 2 / V) / (2 * T i)) =
        (∑ i ∈ s, q i / (2 * T i)) - (∑ i ∈ s, m i ^ 2 / T i) / (2 * V) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hPi_split : Pi = mTot - (∑ i ∈ s, q i / (2 * T i)) - k * Ttot := by
    change (∑ i ∈ s, (m i - q i / (2 * T i))) - k * Ttot =
      mTot - (∑ i ∈ s, q i / (2 * T i)) - k * Ttot
    rw [Finset.sum_sub_distrib]
  have hphi : Phi Sig a sz k V = cfun Sig a sz V * gfun k V := rfl
  have hpsi : psi mTot V Ttot k = mTot - mTot ^ 2 / (2 * Ttot * V) - k * Ttot := rfl
  rw [hphi, hsum_split, hPi_split, ← hamgm, hpsi]
  have hVne : V ≠ 0 := hV.ne'
  have hTne : Ttot ≠ 0 := hTsum.ne'
  field_simp [hVne, hTne]
  ring

/-- Nonnegativity of all 5 slacks in CAP.0 implies `F ≤ Φ(V)`. -/
theorem cap0_floor_of_five_slack {ι : Type*} (s : Finset ι)
    (m q T : ι → ℝ) (Sig a sz k V F : ℝ)
    (hV : 2 * k ≤ V) (hk : 0 < k)
    (hT : ∀ i ∈ s, 0 < T i) (hTsum : 0 < ∑ i ∈ s, T i)
    (hBudget : ∑ i ∈ s, m i ≤ cfun Sig a sz V)
    (hCS : ∀ i ∈ s, m i ^ 2 / V ≤ q i)
    (hSurplus : F ≤ ∑ i ∈ s, (m i - q i / (2 * T i)) - k * ∑ i ∈ s, T i) :
    F ≤ Phi Sig a sz k V := by
  have hVpos : 0 < V := by linarith
  have hid := cap0_five_slack_identity s m q T Sig a sz k V F hVpos hk hTsum
  have hg_nn : 0 ≤ gfun k V := by
    unfold gfun
    have hdiv : 2 * k / V ≤ 1 := by
      rw [div_le_one hVpos]; exact hV
    have hsq : Real.sqrt (2 * k / V) ≤ 1 := by
      calc Real.sqrt (2 * k / V) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdiv
        _ = 1 := by simp
    linarith
  have hs1 : 0 ≤ gfun k V * (cfun Sig a sz V - ∑ i ∈ s, m i) :=
    mul_nonneg hg_nn (sub_nonneg.mpr hBudget)
  have hs2 : 0 ≤ ∑ i ∈ s, (q i - m i ^ 2 / V) / (2 * T i) :=
    Finset.sum_nonneg fun i hi =>
      div_nonneg (sub_nonneg.mpr (hCS i hi)) (by linarith [hT i hi])
  have hs3 : 0 ≤ ((∑ i ∈ s, m i ^ 2 / T i) - (∑ i ∈ s, m i) ^ 2 / ∑ i ∈ s, T i) / (2 * V) := by
    have heng := engel_cauchy_schwarz s m T hT
    have hsub : 0 ≤ (∑ i ∈ s, m i ^ 2 / T i) - (∑ i ∈ s, m i) ^ 2 / ∑ i ∈ s, T i := by
      rw [sub_nonneg, div_le_iff₀ hTsum]
      linarith
    exact div_nonneg hsub (by linarith)
  have hs4 : 0 ≤ (Real.sqrt k * ∑ i ∈ s, T i - (∑ i ∈ s, m i) / Real.sqrt (2 * V)) ^ 2 /
      ∑ i ∈ s, T i := div_nonneg (sq_nonneg _) hTsum.le
  have hs5 : 0 ≤ (∑ i ∈ s, (m i - q i / (2 * T i)) - k * ∑ i ∈ s, T i) - F :=
    sub_nonneg.mpr hSurplus
  linarith

/-- **CAP.0 Step 4: Exact decoupled cost-floor gap identity.**
With `T* = c(v*) / √(2k v*)`, `F = Φ(v*)`, and `s = T* v*`,
`v* − 2(F + k T*)/T* = (s − c(v*))^2 / (s T*) > 0` for `v* > 2k`. -/
theorem cap0_decoupled_cost_floor_gap {Sig a sz k v : ℝ}
    (hk : 0 < k) (hv : 2 * k < v) (hc : 0 < cfun Sig a sz v) :
    let c := cfun Sig a sz v
    let Ts := Topt c v k
    let F := Phi Sig a sz k v
    let s := Ts * v
    v - 2 * (F + k * Ts) / Ts = (s - c) ^ 2 / (s * Ts) ∧
      0 < v - 2 * (F + k * Ts) / Ts := by
  intro c Ts F s
  have hvpos : 0 < v := by linarith
  have h2kv_pos : 0 < 2 * k * v := by positivity
  have hTs_pos : 0 < Ts := div_pos hc (Real.sqrt_pos.mpr h2kv_pos)
  have hs_pos : 0 < s := mul_pos hTs_pos hvpos
  have hF_eq : F = psi c v Ts k := by
    have := (psi_eq_m_gfun_iff hc hvpos hTs_pos hk).mpr rfl
    exact this.symm
  have hgap : v - 2 * (F + k * Ts) / Ts = (s - c) ^ 2 / (s * Ts) := by
    rw [hF_eq]
    unfold psi
    change v - 2 * (c - c ^ 2 / (2 * Ts * v) - k * Ts + k * Ts) / Ts =
      (Ts * v - c) ^ 2 / (Ts * v * Ts)
    field_simp [hTs_pos.ne', hvpos.ne']
    ring
  have hs_gt_c : c < s := by
    change c < c / Real.sqrt (2 * k * v) * v
    have hsq_lt_v : Real.sqrt (2 * k * v) < v := by
      have : 2 * k * v < v ^ 2 := by nlinarith
      calc Real.sqrt (2 * k * v) < Real.sqrt (v ^ 2) := Real.sqrt_lt_sqrt h2kv_pos.le this
        _ = v := Real.sqrt_sq hvpos.le
    have hratio : 1 < v / Real.sqrt (2 * k * v) := by
      rw [one_lt_div (Real.sqrt_pos.mpr h2kv_pos)]
      exact hsq_lt_v
    have : c / Real.sqrt (2 * k * v) * v = c * (v / Real.sqrt (2 * k * v)) := by ring
    rw [this]
    nlinarith
  refine ⟨hgap, ?_⟩
  rw [hgap]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hs_gt_c)) (mul_pos hs_pos hTs_pos)

/-- **Exact optimal execution rate / capacity-to-slope law:**
`T* / λ* = √(v* / (2k)) > 1` for `v* > 2k`. -/
theorem optimal_capacity_to_slope_ratio {Sig a sz k v : ℝ}
    (hk : 0 < k) (hv : 2 * k < v) (hc : 0 < cfun Sig a sz v) :
    let lamStar := cfun Sig a sz v / v
    let Ts := Topt (cfun Sig a sz v) v k
    Ts / lamStar = Real.sqrt (v / (2 * k)) ∧ 1 < Ts / lamStar := by
  intro lamStar Ts
  have hvpos : 0 < v := by linarith
  have h2k_pos : 0 < 2 * k := by linarith
  have hratio : Ts / lamStar = Real.sqrt (v / (2 * k)) := by
    change (cfun Sig a sz v / Real.sqrt (2 * k * v)) / (cfun Sig a sz v / v) =
      Real.sqrt (v / (2 * k))
    have hne_c : cfun Sig a sz v ≠ 0 := hc.ne'
    have hne_sq : Real.sqrt (2 * k * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne_v : v ≠ 0 := hvpos.ne'
    field_simp [hne_c, hne_sq, hne_v]
    rw [Real.sqrt_div hvpos.le, Real.sqrt_mul h2k_pos.le]
    have hsqv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hvpos.le
    have hne_sq2k : Real.sqrt (2 * k) ≠ 0 := (Real.sqrt_pos.mpr h2k_pos).ne'
    have hne_sqv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
    field_simp [hne_sq2k, hne_sqv]
    nlinarith [hsqv]
  refine ⟨hratio, ?_⟩
  rw [hratio]
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ < Real.sqrt (v / (2 * k)) := Real.sqrt_lt_sqrt (by norm_num) (by rw [one_lt_div h2k_pos]; exact hv)

/-- **`V_inf = 2k` floor:** any positive profit `F > 0` requires `V > 2k`. -/
theorem cap0_V_inf_two_k_floor {Sig a sz k V F : ℝ}
    (hsz : 0 < sz) (hV : 0 < V) (hF : 0 < F) (hle : F ≤ Phi Sig a sz k V) :
    2 * k < V := by
  by_contra hnot
  push Not at hnot
  have hc_nn : 0 ≤ cfun Sig a sz V := mul_nonneg hsz.le (Real.sqrt_nonneg _)
  have hratio : 1 ≤ 2 * k / V := by rw [le_div_iff₀ hV]; linarith
  have hg_le : gfun k V ≤ 0 := by
    unfold gfun
    have : 1 ≤ Real.sqrt (2 * k / V) := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt (2 * k / V) := Real.sqrt_le_sqrt hratio
    linarith
  have hPhi_le : Phi Sig a sz k V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_nn hg_le
  linarith

/-- **Closed-form floor for `a = 0` (CAP.0 part 3):**
`Φ(v*(F)) = F`, `v*(F) ≥ 2k`, and `F ≤ Φ(V) → v*(F) ≤ V`. -/
theorem cap0_a_zero_closed_form_floor {Sig sz k F : ℝ}
    (hSig : 0 < Sig) (hsz : 0 < sz) (hk : 0 < k)
    (hF0 : 0 ≤ F) (hFlt : F < sz * Real.sqrt Sig) :
    2 * k ≤ vStarZero F Sig sz k ∧
      Phi Sig 0 sz k (vStarZero F Sig sz k) = F ∧
      (∀ V : ℝ, 0 < V → F ≤ Phi Sig 0 sz k V → vStarZero F Sig sz k ≤ V) := by
  set M := sz * Real.sqrt Sig
  have hMpos : 0 < M := mul_pos hsz (Real.sqrt_pos.mpr hSig)
  set r := 1 - F / M
  have hr_pos : 0 < r := by
    have : F / M < 1 := (div_lt_one hMpos).mpr hFlt
    linarith
  have hr_le : r ≤ 1 := by
    have : 0 ≤ F / M := div_nonneg hF0 hMpos.le
    linarith
  have hv_eq : vStarZero F Sig sz k = 2 * k / r ^ 2 := rfl
  have hge : 2 * k ≤ vStarZero F Sig sz k := by
    rw [hv_eq]
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    rw [le_div_iff₀ hr2_pos]
    nlinarith
  have hphi : Phi Sig 0 sz k (vStarZero F Sig sz k) = F := by
    unfold Phi cfun gfun
    rw [show Sig - 2 * 0 * vStarZero F Sig sz k = Sig by ring]
    have hdiv : 2 * k / vStarZero F Sig sz k = r ^ 2 := by
      rw [hv_eq]
      have h2k_ne : (2 * k : ℝ) ≠ 0 := by linarith
      field_simp [h2k_ne, hr_pos.ne']
    rw [hdiv, Real.sqrt_sq hr_pos.le]
    change M * (1 - (1 - F / M)) = F
    field_simp [hMpos.ne']
    ring
  refine ⟨hge, hphi, fun V hV hle => ?_⟩
  have hle' : F ≤ M * (1 - Real.sqrt (2 * k / V)) := by
    unfold Phi cfun gfun at hle
    simpa [M] using hle
  have hsq_le : Real.sqrt (2 * k / V) ≤ r := by
    have : F / M ≤ 1 - Real.sqrt (2 * k / V) := by
      rw [div_le_iff₀ hMpos]; linarith
    linarith
  have h2kV_le : 2 * k / V ≤ r ^ 2 := by
    calc 2 * k / V = Real.sqrt (2 * k / V) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
  rw [hv_eq, div_le_iff₀ (sq_pos_of_pos hr_pos)]
  rw [div_le_iff₀ hV] at h2kV_le
  linarith

/-! ## Part (ii): Envelope `Phi(V)` peak / critical collapse point `v_crit` and strict monotonicity -/

/-- Equivalence `Φ̃(w) = Φ(w^2)` for `w > 0`. -/
theorem PhiTilde_eq_Phi_sq {Sig a sz k w : ℝ} (hk : 0 ≤ k) (hw : 0 < w) :
    PhiTilde Sig a sz k w = Phi Sig a sz k (w ^ 2) := by
  unfold PhiTilde Phi cfun gfun
  rw [Real.sqrt_div (by linarith), Real.sqrt_sq hw.le]

/-- Exact derivative of the transformed envelope `Φ̃(w) = σ_z √(Σ − 2aw^2)(1 − √(2k)/w)`. -/
theorem PhiTilde_hasDerivAt {Sig a sz k w : ℝ}
    (hw : 0 < w) (hS : 0 < Sig - 2 * a * w ^ 2) :
    HasDerivAt (PhiTilde Sig a sz k)
      (sz * (Sig * Real.sqrt (2 * k) - 2 * a * w ^ 3) /
        (w ^ 2 * Real.sqrt (Sig - 2 * a * w ^ 2))) w := by
  have hd_inner : HasDerivAt (fun x : ℝ => Sig - 2 * a * x ^ 2) (-4 * a * w) w := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * w) w := by
      simpa using (hasDerivAt_pow 2 w)
    have h2 : HasDerivAt (fun x : ℝ => 2 * a * x ^ 2) (2 * a * (2 * w)) w := h1.const_mul (2 * a)
    convert h2.const_sub Sig using 1
    ring
  have hd_sq : HasDerivAt (fun x : ℝ => Real.sqrt (Sig - 2 * a * x ^ 2))
      ((-4 * a * w) / (2 * Real.sqrt (Sig - 2 * a * w ^ 2))) w :=
    hd_inner.sqrt hS.ne'
  have hd_c : HasDerivAt (fun x : ℝ => sz * Real.sqrt (Sig - 2 * a * x ^ 2))
      (sz * ((-4 * a * w) / (2 * Real.sqrt (Sig - 2 * a * w ^ 2)))) w :=
    hd_sq.const_mul sz
  have hd_inv : HasDerivAt (fun x : ℝ => Real.sqrt (2 * k) / x)
      (-Real.sqrt (2 * k) / w ^ 2) w := by
    have h1 := hasDerivAt_inv hw.ne'
    have h2 := h1.const_mul (Real.sqrt (2 * k))
    convert h2 using 1
    · funext x; ring
    · ring
  have hd_g : HasDerivAt (fun x : ℝ => 1 - Real.sqrt (2 * k) / x)
      (Real.sqrt (2 * k) / w ^ 2) w := by
    convert hd_inv.const_sub 1 using 1
    ring
  have hprod := hd_c.mul hd_g
  have hmul :
      sz * (-4 * a * w / (2 * Real.sqrt (Sig - 2 * a * w ^ 2))) * (1 - Real.sqrt (2 * k) / w) +
        sz * Real.sqrt (Sig - 2 * a * w ^ 2) * (Real.sqrt (2 * k) / w ^ 2) =
      sz * (Sig * Real.sqrt (2 * k) - 2 * a * w ^ 3) /
        (w ^ 2 * Real.sqrt (Sig - 2 * a * w ^ 2)) := by
    have hsq_pos : 0 < Real.sqrt (Sig - 2 * a * w ^ 2) := Real.sqrt_pos.mpr hS
    have hwne : w ≠ 0 := hw.ne'
    have hsqne : Real.sqrt (Sig - 2 * a * w ^ 2) ≠ 0 := hsq_pos.ne'
    have hmul_sq : Real.sqrt (Sig - 2 * a * w ^ 2) * Real.sqrt (Sig - 2 * a * w ^ 2) =
        Sig - 2 * a * w ^ 2 := Real.mul_self_sqrt hS.le
    calc
      sz * (-4 * a * w / (2 * Real.sqrt (Sig - 2 * a * w ^ 2))) * (1 - Real.sqrt (2 * k) / w) +
          sz * Real.sqrt (Sig - 2 * a * w ^ 2) * (Real.sqrt (2 * k) / w ^ 2)
        = (sz * (-2 * a * w ^ 2 * (w - Real.sqrt (2 * k))) +
            sz * (Real.sqrt (Sig - 2 * a * w ^ 2) * Real.sqrt (Sig - 2 * a * w ^ 2)) *
              Real.sqrt (2 * k)) / (w ^ 2 * Real.sqrt (Sig - 2 * a * w ^ 2)) := by
            field_simp [hwne, hsqne]; ring
      _ = (sz * (-2 * a * w ^ 2 * (w - Real.sqrt (2 * k))) +
            sz * (Sig - 2 * a * w ^ 2) * Real.sqrt (2 * k)) /
            (w ^ 2 * Real.sqrt (Sig - 2 * a * w ^ 2)) := by rw [hmul_sq]
      _ = sz * (Sig * Real.sqrt (2 * k) - 2 * a * w ^ 3) /
            (w ^ 2 * Real.sqrt (Sig - 2 * a * w ^ 2)) := by ring
  rw [← hmul]
  exact hprod

/-- Exact cubic defining equation for `w_c`: `2 a w_c^3 = Σ √(2k)`. -/
theorem wcrit_cube_eq {Sig a k : ℝ} (ha : 0 < a) (hk : 0 < k) (hSig : 0 < Sig) :
    2 * a * (wcrit Sig a k) ^ 3 = Sig * Real.sqrt (2 * k) := by
  unfold wcrit
  set base := Sig * Real.sqrt (2 * k) / (2 * a)
  have hbase_nn : 0 ≤ base := by positivity
  have hpow : (base ^ ((1 : ℝ) / 3)) ^ 3 = base := by
    have h1 : (base ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (base ^ ((1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ 3).symm
    rw [h1, ← Real.rpow_mul hbase_nn]
    norm_num
  rw [hpow]
  change 2 * a * (Sig * Real.sqrt (2 * k) / (2 * a)) = Sig * Real.sqrt (2 * k)
  field_simp [ha.ne']

/-- Exact equation for `v_crit`: `2 a^2 v_crit^3 = k Σ^2`. -/
theorem vcrit_cube_eq {Sig a k : ℝ} (ha : 0 < a) (hk : 0 < k) (hSig : 0 < Sig) :
    2 * a ^ 2 * (vcrit Sig a k) ^ 3 = k * Sig ^ 2 := by
  have hw := wcrit_cube_eq ha hk hSig
  unfold vcrit
  have hsq := congrArg (fun t => t ^ 2) hw
  have hsq2k : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by linarith)
  have : 4 * a ^ 2 * ((wcrit Sig a k) ^ 2) ^ 3 = (2 * a * (wcrit Sig a k) ^ 3) ^ 2 := by ring
  nlinarith [hsq, hsq2k, this]

/-- Localization of `w_c` inside `(√(2k), √(Σ/(2a)))` under `Σ > 4ak`. -/
theorem wcrit_mem_Ioo {Sig a sz k : ℝ} (h : CapParams Sig a sz k) :
    Real.sqrt (2 * k) < wcrit Sig a k ∧ wcrit Sig a k < Real.sqrt (Vmax Sig a) := by
  have hSig := h.Sig_pos
  have ha := h.ha; have hk := h.hk
  have hw_pos : 0 < wcrit Sig a k := by
    unfold wcrit
    exact Real.rpow_pos_of_pos (by positivity) _
  have hwc := wcrit_cube_eq ha hk hSig
  have hleft : Real.sqrt (2 * k) < wcrit Sig a k := by
    have hcube : (Real.sqrt (2 * k)) ^ 3 < (wcrit Sig a k) ^ 3 := by
      have hsq : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by linarith)
      have hcalc : 2 * a * (Real.sqrt (2 * k)) ^ 3 = 4 * a * k * Real.sqrt (2 * k) := by
        calc 2 * a * (Real.sqrt (2 * k)) ^ 3
            = 2 * a * (Real.sqrt (2 * k) ^ 2) * Real.sqrt (2 * k) := by ring
          _ = 2 * a * (2 * k) * Real.sqrt (2 * k) := by rw [hsq]
          _ = 4 * a * k * Real.sqrt (2 * k) := by ring
      have hsqpos : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by linarith)
      nlinarith [h.hSig, hwc, hcalc, hsqpos, ha]
    by_contra hle; push Not at hle
    exact absurd (pow_le_pow_left₀ hw_pos.le hle 3) (not_le_of_gt hcube)
  have hright : wcrit Sig a k < Real.sqrt (Vmax Sig a) := by
    have hVmax_pos : 0 < Vmax Sig a := by unfold Vmax; exact div_pos hSig (by linarith)
    have hcube : (wcrit Sig a k) ^ 3 < (Real.sqrt (Vmax Sig a)) ^ 3 := by
      have hsq : Real.sqrt (Vmax Sig a) ^ 2 = Vmax Sig a := Real.sq_sqrt hVmax_pos.le
      have hcalc : 2 * a * (Real.sqrt (Vmax Sig a)) ^ 3 = Sig * Real.sqrt (Vmax Sig a) := by
        have h2aV : 2 * a * Vmax Sig a = Sig := by
          unfold Vmax; field_simp [ha.ne']
        calc 2 * a * (Real.sqrt (Vmax Sig a)) ^ 3
            = 2 * a * (Real.sqrt (Vmax Sig a) ^ 2) * Real.sqrt (Vmax Sig a) := by ring
          _ = (2 * a * Vmax Sig a) * Real.sqrt (Vmax Sig a) := by rw [hsq]
          _ = Sig * Real.sqrt (Vmax Sig a) := by rw [h2aV]
      have hlt_sq : Real.sqrt (2 * k) < Real.sqrt (Vmax Sig a) :=
        Real.sqrt_lt_sqrt (by linarith) h.two_k_lt_Vmax
      nlinarith [hSig, hwc, hcalc, hlt_sq, ha]
    by_contra hle; push Not at hle
    exact absurd (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 3) (not_le_of_gt hcube)
  exact ⟨hleft, hright⟩

/-- Localization of `v_crit` inside `(2k, Σ/(2a))` under `Σ > 4ak`. -/
theorem vcrit_mem_Ioo {Sig a sz k : ℝ} (h : CapParams Sig a sz k) :
    vcrit Sig a k ∈ Ioo (2 * k) (Vmax Sig a) := by
  obtain ⟨h1, h2⟩ := wcrit_mem_Ioo h
  have ha := h.ha; have hSig := h.Sig_pos
  unfold vcrit
  have hVmax_pos : 0 < Vmax Sig a := by unfold Vmax; positivity
  constructor
  · have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by linarith [h.hk])] at this
  · have := pow_lt_pow_left₀ h2 (by linarith [Real.sqrt_nonneg (2 * k)]) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hVmax_pos.le] at this

private theorem PhiTilde_continuousOn {Sig a sz k : ℝ} (h : CapParams Sig a sz k) :
    ContinuousOn (PhiTilde Sig a sz k) (Icc (Real.sqrt (2 * k)) (Real.sqrt (Vmax Sig a))) := by
  unfold PhiTilde
  refine (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
    (continuous_const.mul (continuous_pow 2))))).continuousOn.mul ?_
  refine continuousOn_const.sub (continuousOn_const.div continuousOn_id fun w hw => ?_)
  have : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by linarith [h.hk])
  linarith [hw.1]

/-- **Strict monotonicity on the left of `v_crit`:** `Φ` is strictly increasing on `[2k, v_crit]`. -/
theorem Phi_strictMonoOn_left {Sig a sz k : ℝ} (h : CapParams Sig a sz k) :
    StrictMonoOn (Phi Sig a sz k) (Icc (2 * k) (vcrit Sig a k)) := by
  obtain ⟨hw1, hw2⟩ := wcrit_mem_Ioo h
  have hSig := h.Sig_pos
  have hwc := wcrit_cube_eq h.ha h.hk hSig
  have hmono_w : StrictMonoOn (PhiTilde Sig a sz k) (Icc (Real.sqrt (2 * k)) (wcrit Sig a k)) := by
    have ha := h.ha
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (PhiTilde_continuousOn h).mono (Icc_subset_Icc_right hw2.le)
    · intro w hw
      rw [interior_Icc] at hw
      have hwpos : 0 < w := lt_trans (Real.sqrt_pos.mpr (by linarith [h.hk])) hw.1
      have hwlt_V : w < Real.sqrt (Vmax Sig a) := lt_trans hw.2 hw2
      have hS : 0 < Sig - 2 * a * w ^ 2 := by
        have hVmax_pos : 0 < Vmax Sig a := by unfold Vmax; positivity
        have : w ^ 2 < Vmax Sig a := by
          have hsq := pow_lt_pow_left₀ hwlt_V hwpos.le (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt hVmax_pos.le] at hsq
        unfold Vmax at this
        rw [lt_div_iff₀ (by linarith)] at this
        linarith
      rw [(PhiTilde_hasDerivAt (sz := sz) (k := k) hwpos hS).deriv]
      have hnum : 0 < Sig * Real.sqrt (2 * k) - 2 * a * w ^ 3 := by
        have hcube : w ^ 3 < (wcrit Sig a k) ^ 3 :=
          pow_lt_pow_left₀ hw.2 hwpos.le (by norm_num : 3 ≠ 0)
        nlinarith [hwc, ha]
      exact div_pos (mul_pos h.hsz hnum) (mul_pos (sq_pos_of_pos hwpos) (Real.sqrt_pos.mpr hS))
  intro V₁ hV₁ V₂ hV₂ hlt
  have h1pos : 0 < V₁ := by linarith [h.hk, hV₁.1]
  have h2pos : 0 < V₂ := by linarith [h.hk, hV₂.1]
  have hm₁ : Real.sqrt V₁ ∈ Icc (Real.sqrt (2 * k)) (wcrit Sig a k) := by
    refine ⟨Real.sqrt_le_sqrt hV₁.1, ?_⟩
    have := Real.sqrt_le_sqrt hV₁.2
    unfold vcrit at this
    rwa [Real.sqrt_sq (lt_trans (Real.sqrt_pos.mpr (by linarith [h.hk])) hw1).le] at this
  have hm₂ : Real.sqrt V₂ ∈ Icc (Real.sqrt (2 * k)) (wcrit Sig a k) := by
    refine ⟨Real.sqrt_le_sqrt hV₂.1, ?_⟩
    have := Real.sqrt_le_sqrt hV₂.2
    unfold vcrit at this
    rwa [Real.sqrt_sq (lt_trans (Real.sqrt_pos.mpr (by linarith [h.hk])) hw1).le] at this
  have hres := hmono_w hm₁ hm₂ (Real.sqrt_lt_sqrt h1pos.le hlt)
  rwa [PhiTilde_eq_Phi_sq h.hk.le (Real.sqrt_pos.mpr h1pos),
       PhiTilde_eq_Phi_sq h.hk.le (Real.sqrt_pos.mpr h2pos),
       Real.sq_sqrt h1pos.le, Real.sq_sqrt h2pos.le] at hres

/-- **Strict antitonicity on the right of `v_crit`:** `Φ` is strictly decreasing on `[v_crit, Σ/(2a)]`. -/
theorem Phi_strictAntiOn_right {Sig a sz k : ℝ} (h : CapParams Sig a sz k) :
    StrictAntiOn (Phi Sig a sz k) (Icc (vcrit Sig a k) (Vmax Sig a)) := by
  obtain ⟨hw1, hw2⟩ := wcrit_mem_Ioo h
  have hSig := h.Sig_pos
  have hwc := wcrit_cube_eq h.ha h.hk hSig
  have hwc_pos : 0 < wcrit Sig a k := lt_trans (Real.sqrt_pos.mpr (by linarith [h.hk])) hw1
  have hanti_w : StrictAntiOn (PhiTilde Sig a sz k) (Icc (wcrit Sig a k) (Real.sqrt (Vmax Sig a))) := by
    have ha := h.ha
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (PhiTilde_continuousOn h).mono (Icc_subset_Icc_left hw1.le)
    · intro w hw
      rw [interior_Icc] at hw
      have hwpos : 0 < w := lt_trans hwc_pos hw.1
      have hS : 0 < Sig - 2 * a * w ^ 2 := by
        have hVmax_pos : 0 < Vmax Sig a := by unfold Vmax; positivity
        have : w ^ 2 < Vmax Sig a := by
          have hsq := pow_lt_pow_left₀ hw.2 hwpos.le (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt hVmax_pos.le] at hsq
        unfold Vmax at this
        rw [lt_div_iff₀ (by linarith)] at this
        linarith
      rw [(PhiTilde_hasDerivAt (sz := sz) (k := k) hwpos hS).deriv]
      have hnum : Sig * Real.sqrt (2 * k) - 2 * a * w ^ 3 < 0 := by
        have hcube : (wcrit Sig a k) ^ 3 < w ^ 3 :=
          pow_lt_pow_left₀ hw.1 hwc_pos.le (by norm_num : 3 ≠ 0)
        nlinarith [hwc, ha]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.hsz hnum)
        (mul_pos (sq_pos_of_pos hwpos) (Real.sqrt_pos.mpr hS))
  intro V₁ hV₁ V₂ hV₂ hlt
  have hv_mem := vcrit_mem_Ioo h
  have h1pos : 0 < V₁ := by linarith [h.hk, hv_mem.1, hV₁.1]
  have h2pos : 0 < V₂ := by linarith [h.hk, hv_mem.1, hV₂.1]
  have hm₁ : Real.sqrt V₁ ∈ Icc (wcrit Sig a k) (Real.sqrt (Vmax Sig a)) := by
    refine ⟨?_, Real.sqrt_le_sqrt hV₁.2⟩
    have := Real.sqrt_le_sqrt hV₁.1
    unfold vcrit at this
    rwa [Real.sqrt_sq hwc_pos.le] at this
  have hm₂ : Real.sqrt V₂ ∈ Icc (wcrit Sig a k) (Real.sqrt (Vmax Sig a)) := by
    refine ⟨?_, Real.sqrt_le_sqrt hV₂.2⟩
    have := Real.sqrt_le_sqrt hV₂.1
    unfold vcrit at this
    rwa [Real.sqrt_sq hwc_pos.le] at this
  have hres := hanti_w hm₁ hm₂ (Real.sqrt_lt_sqrt h1pos.le hlt)
  rwa [PhiTilde_eq_Phi_sq h.hk.le (Real.sqrt_pos.mpr h1pos),
       PhiTilde_eq_Phi_sq h.hk.le (Real.sqrt_pos.mpr h2pos),
       Real.sq_sqrt h1pos.le, Real.sq_sqrt h2pos.le] at hres

/-- Global envelope peak: `Φ(V) ≤ F_c = Φ(v_crit)` on `[2k, V_max]`. -/
theorem Phi_le_Fc {Sig a sz k V : ℝ} (h : CapParams Sig a sz k)
    (hV : V ∈ Icc (2 * k) (Vmax Sig a)) :
    Phi Sig a sz k V ≤ Phi Sig a sz k (vcrit Sig a k) := by
  have hv := vcrit_mem_Ioo h
  rcases le_or_gt V (vcrit Sig a k) with hle | hgt
  · exact (Phi_strictMonoOn_left h).monotoneOn ⟨hV.1, hle⟩ ⟨hv.1.le, le_rfl⟩ hle
  · exact (Phi_strictAntiOn_right h).antitoneOn ⟨le_rfl, hv.2.le⟩ ⟨hgt.le, hV.2⟩ hgt.le

/-- Strict peak inequality: `Φ(V) < F_c` for `V ∈ [2k, V_max]` with `V ≠ v_crit`. -/
theorem Phi_lt_Fc_of_ne {Sig a sz k V : ℝ} (h : CapParams Sig a sz k)
    (hV : V ∈ Icc (2 * k) (Vmax Sig a)) (hne : V ≠ vcrit Sig a k) :
    Phi Sig a sz k V < Phi Sig a sz k (vcrit Sig a k) := by
  have hv := vcrit_mem_Ioo h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Phi_strictMonoOn_left h ⟨hV.1, hlt.le⟩ ⟨hv.1.le, le_rfl⟩ hlt
  · exact Phi_strictAntiOn_right h ⟨le_rfl, hv.2.le⟩ ⟨hgt.le, hV.2⟩ hgt

/-- `F_c = Φ(v_crit) > 0` in the informative regime `Σ > 4ak`. -/
theorem Fc_pos {Sig a sz k : ℝ} (h : CapParams Sig a sz k) :
    0 < Phi Sig a sz k (vcrit Sig a k) := by
  have hv := vcrit_mem_Ioo h
  have hS : 0 < Sig - 2 * a * vcrit Sig a k := by
    have := hv.2; unfold Vmax at this
    rw [lt_div_iff₀ (by linarith [h.ha])] at this; linarith
  have hdiv : 2 * k / vcrit Sig a k < 1 := by
    rw [div_lt_one (by linarith [h.hk, hv.1])]; exact hv.1
  have hg : 0 < gfun k (vcrit Sig a k) := by
    unfold gfun
    have : Real.sqrt (2 * k / vcrit Sig a k) < 1 := by
      have h2k_nn : 0 ≤ 2 * k / vcrit Sig a k := div_nonneg (by linarith [h.hk]) (by linarith [h.hk, hv.1])
      calc Real.sqrt (2 * k / vcrit Sig a k) < Real.sqrt 1 := Real.sqrt_lt_sqrt h2k_nn hdiv
        _ = 1 := by simp
    linarith
  exact mul_pos (mul_pos h.hsz (Real.sqrt_pos.mpr hS)) hg

/-- **Collapse threshold:** for `F > F_c`, no stationary `V ∈ (0, V_max]` satisfies `F ≤ Φ(V)`. -/
theorem no_informative_profile_of_F_gt_Fc {Sig a sz k F V : ℝ}
    (h : CapParams Sig a sz k) (hF : Phi Sig a sz k (vcrit Sig a k) < F)
    (hV : V ∈ Ioc 0 (Vmax Sig a)) :
    Phi Sig a sz k V < F := by
  by_cases hV2k : V < 2 * k
  · have hc_nn : 0 ≤ cfun Sig a sz V := mul_nonneg h.hsz.le (Real.sqrt_nonneg _)
    have hdiv : 1 ≤ 2 * k / V := by rw [le_div_iff₀ hV.1]; linarith
    have hg : gfun k V ≤ 0 := by
      unfold gfun
      have : 1 ≤ Real.sqrt (2 * k / V) := by
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt (2 * k / V) := Real.sqrt_le_sqrt hdiv
      linarith
    have hFc := Fc_pos h
    have hPhi_le : Phi Sig a sz k V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_nn hg
    linarith
  · push Not at hV2k
    exact lt_of_le_of_lt (Phi_le_Fc h ⟨hV2k, hV.2⟩) hF

/-- **Non-informative regime (`Σ ≤ 4ak`):** `Φ(V) ≤ 0` on `(0, V_max]`. -/
theorem Phi_nonpos_of_noninformative {Sig a sz k V : ℝ}
    (ha : 0 < a) (hsz : 0 < sz) (hSig : Sig ≤ 4 * a * k)
    (hV : 0 < V) :
    Phi Sig a sz k V ≤ 0 := by
  by_cases hV2k : V ≤ 2 * k
  · have hc_nn : 0 ≤ cfun Sig a sz V := mul_nonneg hsz.le (Real.sqrt_nonneg _)
    have hdiv : 1 ≤ 2 * k / V := by rw [le_div_iff₀ hV]; linarith
    have hg : gfun k V ≤ 0 := by
      unfold gfun
      have : 1 ≤ Real.sqrt (2 * k / V) := by
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt (2 * k / V) := Real.sqrt_le_sqrt hdiv
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hc_nn hg
  · push Not at hV2k
    have hS : Sig - 2 * a * V ≤ 0 := by nlinarith
    have hc : cfun Sig a sz V = 0 := by
      unfold cfun; rw [Real.sqrt_eq_zero_of_nonpos hS, mul_zero]
    unfold Phi; rw [hc, zero_mul]

/-- For `a = 0`, `Φ(V) = σ_z √Σ (1 − √(2k/V))` is strictly increasing on `[2k, ∞)`. -/
theorem Phi_zero_strictMonoOn {Sig sz k : ℝ} (hSig : 0 < Sig) (hsz : 0 < sz) (hk : 0 < k) :
    StrictMonoOn (Phi Sig 0 sz k) (Ici (2 * k)) := by
  intro V₁ hV₁ V₂ hV₂ hlt
  have h1pos : 0 < V₁ := by linarith [hk, hV₁.out]
  have h2pos : 0 < V₂ := by linarith [hk, hV₂.out]
  unfold Phi cfun gfun
  rw [show Sig - 2 * 0 * V₁ = Sig by ring, show Sig - 2 * 0 * V₂ = Sig by ring]
  have hM : 0 < sz * Real.sqrt Sig := mul_pos hsz (Real.sqrt_pos.mpr hSig)
  have hdiv : 2 * k / V₂ < 2 * k / V₁ :=
    div_lt_div_of_pos_left (by linarith) h1pos hlt
  have hsq : Real.sqrt (2 * k / V₂) < Real.sqrt (2 * k / V₁) :=
    Real.sqrt_lt_sqrt (by positivity) hdiv
  nlinarith

/-! ## Part (iii): Symmetric `N`-player root `h_N(V) = 0` (CAP.1–CAP.5) and limit `V_N → 2k` -/

private theorem qfun_strictAntiOn {Sig a : ℝ} (hSig : 0 < Sig) :
    StrictAntiOn (qfun Sig a) (Ioi 0) := by
  intro V₁ hV₁ V₂ hV₂ hlt
  unfold qfun
  have h1 : (Sig - 2 * a * V₁) / V₁ = Sig / V₁ - 2 * a := by field_simp [hV₁.out.ne']
  have h2 : (Sig - 2 * a * V₂) / V₂ = Sig / V₂ - 2 * a := by field_simp [hV₂.out.ne']
  rw [h1, h2]
  linarith [div_lt_div_of_pos_left hSig hV₁.out hlt]

private theorem qfun_nonneg {Sig a V : ℝ} (ha : 0 < a) (hV : V ∈ Ioc 0 (Vmax Sig a)) :
    0 ≤ qfun Sig a V := by
  unfold qfun
  apply div_nonneg _ hV.1.le
  have := hV.2; unfold Vmax at this
  rw [le_div_iff₀ (by linarith)] at this; linarith

private theorem frac_q_mono {a N q₁ q₂ : ℝ} (ha : 0 < a) (hN1 : 1 ≤ N)
    (hq₁ : 0 ≤ q₁) (hle : q₁ ≤ q₂) :
    q₁ / (2 * (N * a + (N - 1) * q₁)) ≤ q₂ / (2 * (N * a + (N - 1) * q₂)) := by
  have hd₁ : 0 < 2 * (N * a + (N - 1) * q₁) := by nlinarith
  have hd₂ : 0 < 2 * (N * a + (N - 1) * q₂) := by nlinarith
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hdiff : q₂ * (2 * (N * a + (N - 1) * q₁)) - q₁ * (2 * (N * a + (N - 1) * q₂)) =
      2 * N * a * (q₂ - q₁) := by ring
  have hnn : 0 ≤ 2 * N * a * (q₂ - q₁) := mul_nonneg (by nlinarith) (sub_nonneg.mpr hle)
  linarith

/-- **`h_N` is strictly increasing in `V` on `(0, V_max]`.** -/
theorem hN_strictMonoOn {Sig a sz k N : ℝ} (h : CapParams Sig a sz k) (hN1 : 1 ≤ N) :
    StrictMonoOn (hN Sig a k N) (Ioc 0 (Vmax Sig a)) := by
  intro V₁ hV₁ V₂ hV₂ hlt
  unfold hN
  have hsq : Real.sqrt (V₁ / (2 * k)) < Real.sqrt (V₂ / (2 * k)) :=
    Real.sqrt_lt_sqrt (div_nonneg hV₁.1.le (by linarith [h.hk]))
      (div_lt_div_of_pos_right hlt (by linarith [h.hk]))
  have hqle : qfun Sig a V₂ ≤ qfun Sig a V₁ :=
    (qfun_strictAntiOn h.Sig_pos hV₁.1 hV₂.1 hlt).le
  have hfle := frac_q_mono h.ha hN1 (qfun_nonneg h.ha hV₂) hqle
  linarith

/-- `h_N(2k) < 0` in the informative regime `Σ > 4ak`. -/
theorem hN_two_k_neg {Sig a sz k N : ℝ} (h : CapParams Sig a sz k) (hN1 : 1 ≤ N) :
    hN Sig a k N (2 * k) < 0 := by
  unfold hN
  have hsq : Real.sqrt (2 * k / (2 * k)) = 1 := by
    rw [div_self (by linarith [h.hk] : (2 * k : ℝ) ≠ 0), Real.sqrt_one]
  have hqpos : 0 < qfun Sig a (2 * k) := by
    unfold qfun
    exact div_pos (by linarith [h.hSig]) (by linarith [h.hk])
  have hden : 0 < 2 * (N * a + (N - 1) * qfun Sig a (2 * k)) := by nlinarith [h.ha, hN1, hqpos]
  rw [hsq]
  linarith [div_pos hqpos hden]

/-- `h_N(V_max) > 0` in the informative regime `Σ > 4ak`. -/
theorem hN_Vmax_pos {Sig a sz k N : ℝ} (h : CapParams Sig a sz k) :
    0 < hN Sig a k N (Vmax Sig a) := by
  unfold hN
  have hq0 : qfun Sig a (Vmax Sig a) = 0 := by
    unfold qfun Vmax
    have : Sig - 2 * a * (Sig / (2 * a)) = 0 := by field_simp [h.ha.ne']; ring
    rw [this, zero_div]
  rw [hq0, zero_div, sub_zero]
  have hratio : 1 < Vmax Sig a / (2 * k) := by
    rw [one_lt_div (by linarith [h.hk])]
    exact h.two_k_lt_Vmax
  have hsq : 1 < Real.sqrt (Vmax Sig a / (2 * k)) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ < Real.sqrt (Vmax Sig a / (2 * k)) := Real.sqrt_lt_sqrt (by norm_num) hratio
  linarith

private theorem hN_continuousOn {Sig a sz k N : ℝ} (h : CapParams Sig a sz k) (hN1 : 1 ≤ N) :
    ContinuousOn (hN Sig a k N) (Icc (2 * k) (Vmax Sig a)) := by
  unfold hN qfun
  refine ((Real.continuous_sqrt.comp (continuous_id.div_const (2 * k))).sub
    continuous_const).continuousOn.sub ?_
  have hqcont : ContinuousOn (fun V : ℝ => (Sig - 2 * a * V) / V) (Icc (2 * k) (Vmax Sig a)) :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div continuousOn_id
      fun V hV => by linarith [h.hk, hV.1]
  refine hqcont.div
    (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hqcont)))
    fun V hV => ?_
  have hVpos : 0 < V := by linarith [h.hk, hV.1]
  have hqnn : 0 ≤ (Sig - 2 * a * V) / V := qfun_nonneg h.ha ⟨hVpos, hV.2⟩
  nlinarith [h.ha, hN1, hqnn]

/-- **CAP.1 (Existence & Uniqueness):** for every real `N ≥ 1`, `h_N(V) = 0` has a unique root
in `(2k, Σ/(2a))`. -/
theorem hN_existsUnique_root {Sig a sz k N : ℝ} (h : CapParams Sig a sz k) (hN1 : 1 ≤ N) :
    ∃! V : ℝ, V ∈ Ioo (2 * k) (Vmax Sig a) ∧ hN Sig a k N V = 0 := by
  have hle : 2 * k ≤ Vmax Sig a := h.two_k_lt_Vmax.le
  have hneg := hN_two_k_neg h hN1
  have hpos := hN_Vmax_pos h (N := N)
  have hivt := intermediate_value_Icc hle (hN_continuousOn h hN1)
  have hmem : (0 : ℝ) ∈ Icc (hN Sig a k N (2 * k)) (hN Sig a k N (Vmax Sig a)) :=
    ⟨hneg.le, hpos.le⟩
  obtain ⟨V, hV_icc, hV0⟩ := hivt hmem
  have hne_l : V ≠ 2 * k := fun heq => by rw [heq] at hV0; linarith
  have hne_r : V ≠ Vmax Sig a := fun heq => by rw [heq] at hV0; linarith
  have hV_ioo : V ∈ Ioo (2 * k) (Vmax Sig a) :=
    ⟨lt_of_le_of_ne hV_icc.1 hne_l.symm, lt_of_le_of_ne hV_icc.2 hne_r⟩
  refine ⟨V, ⟨hV_ioo, hV0⟩, fun W ⟨hW_ioo, hW0⟩ => ?_⟩
  have hmono := hN_strictMonoOn h hN1
  have hV_ioc : V ∈ Ioc 0 (Vmax Sig a) := ⟨by linarith [h.hk, hV_ioo.1], hV_ioo.2.le⟩
  have hW_ioc : W ∈ Ioc 0 (Vmax Sig a) := ⟨by linarith [h.hk, hW_ioo.1], hW_ioo.2.le⟩
  rcases lt_trichotomy W V with hlt | rfl | hgt
  · linarith [hmono hW_ioc hV_ioc hlt]
  · rfl
  · linarith [hmono hV_ioc hW_ioc hgt]

/-- **`h_N(V)` is strictly increasing in `N`** for fixed `V ∈ (0, V_max)`. -/
theorem hN_strictMono_N {Sig a sz k N₁ N₂ V : ℝ}
    (h : CapParams Sig a sz k) (hN₁ : 1 ≤ N₁) (hlt : N₁ < N₂)
    (hV : V ∈ Ioo (2 * k) (Vmax Sig a)) :
    hN Sig a k N₁ V < hN Sig a k N₂ V := by
  unfold hN
  have hqpos : 0 < qfun Sig a V := by
    unfold qfun
    have := hV.2; unfold Vmax at this
    rw [lt_div_iff₀ (by linarith [h.ha])] at this
    exact div_pos (by linarith) (by linarith [h.hk, hV.1])
  have hd₁ : 0 < 2 * (N₁ * a + (N₁ - 1) * qfun Sig a V) := by nlinarith [h.ha, hN₁, hqpos]
  have hd₂ : 0 < 2 * (N₂ * a + (N₂ - 1) * qfun Sig a V) := by nlinarith [h.ha, hN₁, hlt, hqpos]
  have hdlt : 2 * (N₁ * a + (N₁ - 1) * qfun Sig a V) < 2 * (N₂ * a + (N₂ - 1) * qfun Sig a V) := by
    nlinarith [h.ha, hqpos, hlt]
  have hflt : qfun Sig a V / (2 * (N₂ * a + (N₂ - 1) * qfun Sig a V)) <
      qfun Sig a V / (2 * (N₁ * a + (N₁ - 1) * qfun Sig a V)) :=
    div_lt_div_of_pos_left hqpos hd₁ hdlt
  linarith

/-- **Strict monotonicity of roots in `N`:** `N₁ < N₂ ⇒ V_{N₂} < V_{N₁}`. -/
theorem V_N_strictAnti_N {Sig a sz k N₁ N₂ V₁ V₂ : ℝ}
    (h : CapParams Sig a sz k) (hN₁ : 1 ≤ N₁) (hlt : N₁ < N₂)
    (hV₁ : V₁ ∈ Ioo (2 * k) (Vmax Sig a)) (h0₁ : hN Sig a k N₁ V₁ = 0)
    (hV₂ : V₂ ∈ Ioo (2 * k) (Vmax Sig a)) (h0₂ : hN Sig a k N₂ V₂ = 0) :
    V₂ < V₁ := by
  have hN₂ : 1 ≤ N₂ := by linarith
  have hpos : 0 < hN Sig a k N₂ V₁ := by
    have := hN_strictMono_N h hN₁ hlt hV₁
    linarith
  by_contra hle; push Not at hle
  have hmono := hN_strictMonoOn h hN₂
  have hm₁ : V₁ ∈ Ioc 0 (Vmax Sig a) := ⟨by linarith [h.hk, hV₁.1], hV₁.2.le⟩
  have hm₂ : V₂ ∈ Ioc 0 (Vmax Sig a) := ⟨by linarith [h.hk, hV₂.1], hV₂.2.le⟩
  rcases eq_or_lt_of_le hle with rfl | hgt
  · linarith
  · linarith [hmono hm₁ hm₂ hgt]

/-- **Limit `V_N → 2k` as `N → ∞` (CAP.1).** -/
theorem V_N_tendsto_two_k {Sig a sz k : ℝ} (h : CapParams Sig a sz k)
    (V : ℕ → ℝ) (hdom : ∀ n : ℕ, 1 ≤ n → V n ∈ Ioo (2 * k) (Vmax Sig a))
    (hroot : ∀ n : ℕ, 1 ≤ n → hN Sig a k (n : ℝ) (V n) = 0) :
    Tendsto V atTop (𝓝 (2 * k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (ε / 2) ((Vmax Sig a - 2 * k) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith [h.two_k_lt_Vmax])
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hVδ_mem : 2 * k + δ ∈ Ioo (2 * k) (Vmax Sig a) := by
    refine ⟨by linarith, ?_⟩
    have := min_le_right (ε / 2) ((Vmax Sig a - 2 * k) / 2)
    linarith [h.two_k_lt_Vmax]
  set η := Real.sqrt ((2 * k + δ) / (2 * k)) - 1
  have hη_pos : 0 < η := by
    have : 1 < (2 * k + δ) / (2 * k) := by rw [one_lt_div (by linarith [h.hk])]; linarith
    have : 1 < Real.sqrt ((2 * k + δ) / (2 * k)) := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ < Real.sqrt ((2 * k + δ) / (2 * k)) := Real.sqrt_lt_sqrt (by norm_num) this
    linarith
  set q₀ := qfun Sig a (2 * k + δ)
  have hq₀_pos : 0 < q₀ := by
    unfold q₀ qfun
    have := hVδ_mem.2; unfold Vmax at this
    rw [lt_div_iff₀ (by linarith [h.ha])] at this
    exact div_pos (by linarith) (by linarith [h.hk, hδ_pos])
  obtain ⟨M, hM⟩ := exists_nat_gt (q₀ / (2 * a * η) + 1)
  refine ⟨M, fun n hn => ?_⟩
  have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_gt : q₀ / (2 * a * η) + 1 < (n : ℝ) := lt_of_lt_of_le hM hMn
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) < (n : ℝ) := by
      have hnn : 0 ≤ q₀ / (2 * a * η) := div_nonneg hq₀_pos.le (by have := h.ha; positivity)
      linarith
    exact_mod_cast h1.le
  have hden_gt : q₀ < η * (2 * ((n : ℝ) * a + ((n : ℝ) - 1) * q₀)) := by
    have h1 : q₀ / (2 * a * η) < (n : ℝ) := by linarith
    have h2 : q₀ < (n : ℝ) * (2 * a * η) := (div_lt_iff₀ (by have := h.ha; positivity)).mp h1
    have h3 : 0 ≤ ((n : ℝ) - 1) * q₀ := mul_nonneg (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]) hq₀_pos.le
    nlinarith [hη_pos]
  have hden_pos : 0 < 2 * ((n : ℝ) * a + ((n : ℝ) - 1) * q₀) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith [h.ha, hq₀_pos]
  have hh_pos : 0 < hN Sig a k (n : ℝ) (2 * k + δ) := by
    unfold hN
    have : q₀ / (2 * ((n : ℝ) * a + ((n : ℝ) - 1) * q₀)) < η := by
      rw [div_lt_iff₀ hden_pos]; exact hden_gt
    change 0 < η - q₀ / (2 * ((n : ℝ) * a + ((n : ℝ) - 1) * q₀))
    linarith
  have hVn_lt : V n < 2 * k + δ := by
    by_contra hge; push Not at hge
    have hmono := hN_strictMonoOn h (show (1 : ℝ) ≤ n by exact_mod_cast hn1)
    have h1_ioc : 2 * k + δ ∈ Ioc 0 (Vmax Sig a) := ⟨by linarith [h.hk, hδ_pos], hVδ_mem.2.le⟩
    have h2_ioc : V n ∈ Ioc 0 (Vmax Sig a) := ⟨by linarith [h.hk, (hdom n hn1).1], (hdom n hn1).2.le⟩
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq, hroot n hn1] at hh_pos; linarith
    · linarith [hmono h1_ioc h2_ioc hgt, hroot n hn1]
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hdom n hn1).1)]
  linarith

/-- **CAP.1′ (Symmetry):** any interior best-response profile with identical `k` and common ratio
`u = T_i / β_i` is symmetric (`β_i = β_j`, `T_i = T_j`). -/
theorem cap1_prime_symmetry {ι : Type*} (a q lam u : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hlam : 0 < lam) (β T : ι → ℝ)
    (hpos : ∀ i, 0 < a + q - lam * β i)
    (hT : ∀ i, T i = u * β i)
    (hBR : ∀ i, T i = β i + lam * β i ^ 2 / (2 * (a + q - lam * β i)))
    (hβ : ∀ i, 0 < β i) :
    ∀ i j, β i = β j ∧ T i = T j := by
  intro i j
  have hrel : ∀ l, u - 1 = lam * β l / (2 * (a + q - lam * β l)) := fun l => by
    have h1 := hT l
    have h2 := hBR l
    have hden : 2 * (a + q - lam * β l) ≠ 0 := by linarith [hpos l]
    have hβne : β l ≠ 0 := (hβ l).ne'
    have heq : (u - 1) * β l = lam * β l ^ 2 / (2 * (a + q - lam * β l)) := by linarith
    have : (u - 1) * β l = (lam * β l / (2 * (a + q - lam * β l))) * β l := by
      rw [heq]; field_simp [hden]
    exact mul_right_cancel₀ hβne this
  have heq_f : lam * β i / (2 * (a + q - lam * β i)) =
      lam * β j / (2 * (a + q - lam * β j)) := by linarith [hrel i, hrel j]
  have hdi : 2 * (a + q - lam * β i) ≠ 0 := by linarith [hpos i]
  have hdj : 2 * (a + q - lam * β j) ≠ 0 := by linarith [hpos j]
  rw [div_eq_div_iff hdi hdj] at heq_f
  have hfactor : 2 * lam * (a + q) * (β i - β j) = 0 := by linarith
  have hcoef : 2 * lam * (a + q) ≠ 0 := by positivity
  have hβeq : β i = β j := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hcoef)
  exact ⟨hβeq, by rw [hT i, hT j, hβeq]⟩

/-- **CAP.2 (Equilibrium profit lies on the envelope):**
with `N β V = c(V)` and `T = β √(V/(2k))`, per-insider profit equals `Φ(V) / N > 0`. -/
theorem cap2_equilibrium_profit_eq_Phi_div_N {Sig a sz k N V β T : ℝ}
    (h : CapParams Sig a sz k) (hN1 : 1 ≤ N) (hV : V ∈ Ioo (2 * k) (Vmax Sig a))
    (hbV : N * β * V = cfun Sig a sz V)
    (hT : T = β * Real.sqrt (V / (2 * k))) :
    (β - β ^ 2 / (2 * T)) * V - k * T = Phi Sig a sz k V / N ∧
      0 < Phi Sig a sz k V / N := by
  have hNpos : 0 < N := by linarith
  have hVpos : 0 < V := by linarith [h.hk, hV.1]
  have hSpos : 0 < Sig - 2 * a * V := by
    have := hV.2; unfold Vmax at this
    rw [lt_div_iff₀ (by linarith [h.ha])] at this; linarith
  have hcpos : 0 < cfun Sig a sz V := mul_pos h.hsz (Real.sqrt_pos.mpr hSpos)
  have hβpos : 0 < β := by
    have : 0 < N * V := mul_pos hNpos hVpos
    nlinarith
  set u := Real.sqrt (V / (2 * k))
  have hupos : 0 < u := Real.sqrt_pos.mpr (div_pos hVpos (by linarith [h.hk]))
  have hu2 : u ^ 2 = V / (2 * k) := Real.sq_sqrt (div_nonneg hVpos.le (by linarith [h.hk]))
  have hkT : k * T = β * V / (2 * u) := by
    rw [hT]
    have hkne : k ≠ 0 := h.hk.ne'
    have hune : u ≠ 0 := hupos.ne'
    have h2ku2 : 2 * k * u ^ 2 = V := by
      rw [hu2]; field_simp [hkne]
    field_simp [hune]
    calc k * u ^ 2 * 2 = 2 * k * u ^ 2 := by ring
      _ = V := h2ku2
  have hinv_u : 1 / u = Real.sqrt (2 * k / V) := by
    unfold u
    rw [one_div, ← Real.sqrt_inv, inv_div]
  have hprof : (β - β ^ 2 / (2 * T)) * V - k * T = Phi Sig a sz k V / N := by
    rw [hkT, hT]
    have hβne : β ≠ 0 := hβpos.ne'
    have hune : u ≠ 0 := hupos.ne'
    have hlhs : (β - β ^ 2 / (2 * (β * u))) * V - β * V / (2 * u) = β * V * (1 - 1 / u) := by
      field_simp [hβne, hune]; ring
    rw [hlhs, hinv_u]
    unfold Phi gfun
    have hβV : β * V = cfun Sig a sz V / N := by
      rw [eq_div_iff hNpos.ne']; linarith
    rw [hβV]; ring
  have hgpos : 0 < gfun k V := by
    unfold gfun
    have hdiv : 2 * k / V < 1 := by rw [div_lt_one hVpos]; exact hV.1
    have : Real.sqrt (2 * k / V) < 1 := by
      calc Real.sqrt (2 * k / V) < Real.sqrt 1 :=
            Real.sqrt_lt_sqrt (div_nonneg (by linarith [h.hk]) hVpos.le) hdiv
        _ = 1 := by simp
    linarith
  exact ⟨hprof, div_pos (mul_pos hcpos hgpos) hNpos⟩

/-- **CAP.3 (Monopoly at the peak, `a > 0`):** `h_1(v_crit) = 0`, so `V_1 = v_crit` and profit = `F_c`. -/
theorem cap3_monopoly_eq_vcrit {Sig a sz k : ℝ} (h : CapParams Sig a sz k) :
    hN Sig a k 1 (vcrit Sig a k) = 0 ∧
      (∀ V ∈ Ioo (2 * k) (Vmax Sig a), hN Sig a k 1 V = 0 → V = vcrit Sig a k) := by
  have hv := vcrit_mem_Ioo h
  have hvpos : 0 < vcrit Sig a k := by linarith [h.hk, hv.1]
  have hSpos : 0 < Sig - 2 * a * vcrit Sig a k := by
    have := hv.2; unfold Vmax at this
    rw [lt_div_iff₀ (by linarith [h.ha])] at this; linarith
  have hw := wcrit_cube_eq h.ha h.hk h.Sig_pos
  have hwc_pos : 0 < wcrit Sig a k := by
    unfold wcrit; exact Real.rpow_pos_of_pos (by have := h.Sig_pos; have := h.ha; have := h.hk; positivity) _
  have hroot : hN Sig a k 1 (vcrit Sig a k) = 0 := by
    unfold hN qfun
    simp only [sub_self, zero_mul, add_zero, one_mul]
    have hsimp : (Sig - 2 * a * vcrit Sig a k) / vcrit Sig a k / (2 * a) =
        Sig / (2 * a * vcrit Sig a k) - 1 := by
      field_simp [h.ha.ne', hvpos.ne']
    rw [hsimp]
    have hsq : Real.sqrt (vcrit Sig a k / (2 * k)) = wcrit Sig a k / Real.sqrt (2 * k) := by
      unfold vcrit
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hwc_pos.le]
    rw [hsq]
    have heq : wcrit Sig a k / Real.sqrt (2 * k) = Sig / (2 * a * vcrit Sig a k) := by
      unfold vcrit
      have hsq2k : Real.sqrt (2 * k) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [h.hk])).ne'
      field_simp [hsq2k, h.ha.ne', hwc_pos.ne']
      linarith [hw]
    linarith
  refine ⟨hroot, fun V hV h0 => ?_⟩
  exact (hN_existsUnique_root h le_rfl).unique ⟨hV, h0⟩ ⟨hv, hroot⟩

/-- **CAP.4 (Free-entry exact attainment iff `f = π_N`):**
For `N = N*(f)` with `π_N = Φ(V_N)/N ≥ f`, both `V_N, v*(Nf) ∈ [2k, v_crit]` imply
`v*(Nf) ≤ V_N` with equality iff `f = π_N`. -/
theorem cap4_free_entry_exact_attainment_iff {Sig a sz k N f VN vStar : ℝ}
    (h : CapParams Sig a sz k) (hN : 0 < N)
    (hVN : VN ∈ Icc (2 * k) (vcrit Sig a k))
    (hvStar : vStar ∈ Icc (2 * k) (vcrit Sig a k))
    (hvEq : Phi Sig a sz k vStar = N * f)
    (hFeas : f ≤ Phi Sig a sz k VN / N) :
    vStar ≤ VN ∧ (vStar = VN ↔ f = Phi Sig a sz k VN / N) := by
  have hphi_le : Phi Sig a sz k vStar ≤ Phi Sig a sz k VN := by
    rw [hvEq]
    have := (le_div_iff₀ hN).mp hFeas
    linarith
  have hmono := Phi_strictMonoOn_left h
  have hle : vStar ≤ VN := by
    by_contra hgt; push Not at hgt
    linarith [hmono hVN hvStar hgt]
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [← heq, hvEq]
    field_simp [hN.ne']
  · intro heq
    have hphi_eq : Phi Sig a sz k vStar = Phi Sig a sz k VN := by
      rw [hvEq, heq]; field_simp [hN.ne']
    rcases lt_trichotomy vStar VN with hlt | heqV | hgt
    · linarith [hmono hvStar hVN hlt]
    · exact heqV
    · linarith [hmono hVN hvStar hgt]

/-- **CAP.5 (Closed form for `a = 0`, `N ≥ 2`):**
`V_N = 2k (1 + 1/(2N − 2))^2`, `h_N(V_N) = 0`, `Φ(V_N) = σ_z √Σ / (2N − 1)`,
and `π_N = σ_z √Σ / (N (2N − 1))`. -/
theorem cap5_closed_form_a_zero {Sig sz k N : ℝ}
    (hSig : 0 < Sig) (hsz : 0 < sz) (hk : 0 < k) (hN2 : 2 ≤ N) :
    let VN := 2 * k * (1 + 1 / (2 * N - 2)) ^ 2
    let piN := sz * Real.sqrt Sig / (N * (2 * N - 1))
    2 * k < VN ∧
      hN Sig 0 k N VN = 0 ∧
      Phi Sig 0 sz k VN = sz * Real.sqrt Sig / (2 * N - 1) ∧
      Phi Sig 0 sz k VN / N = piN := by
  intro VN piN
  have h2N2 : 0 < 2 * N - 2 := by linarith
  have h2N1 : 0 < 2 * N - 1 := by linarith
  have hNpos : 0 < N := by linarith
  have hrat_pos : 0 < 1 + 1 / (2 * N - 2) := by
    linarith [div_pos one_pos h2N2]
  have hrat_eq : 1 + 1 / (2 * N - 2) = (2 * N - 1) / (2 * N - 2) := by
    have hne : 2 * N - 2 ≠ 0 := h2N2.ne'
    rw [eq_div_iff hne]
    calc (1 + 1 / (2 * N - 2)) * (2 * N - 2)
        = (2 * N - 2) + (1 / (2 * N - 2)) * (2 * N - 2) := by ring
      _ = (2 * N - 2) + 1 := by rw [div_mul_cancel₀ _ hne]
      _ = 2 * N - 1 := by ring
  have hV_gt : 2 * k < VN := by
    change 2 * k < 2 * k * (1 + 1 / (2 * N - 2)) ^ 2
    have h1 : 1 < 1 + 1 / (2 * N - 2) := by linarith [div_pos one_pos h2N2]
    have hsq1 : 1 < (1 + 1 / (2 * N - 2)) ^ 2 := by nlinarith
    nlinarith
  have hroot : hN Sig 0 k N VN = 0 := by
    unfold hN qfun
    have hq_eq : (Sig - 2 * 0 * VN) / VN = Sig / VN := by ring
    rw [hq_eq]
    have hVN_pos : 0 < VN := by linarith
    have hq_pos : 0 < Sig / VN := div_pos hSig hVN_pos
    have hfrac : (Sig / VN) / (2 * (N * 0 + (N - 1) * (Sig / VN))) = 1 / (2 * N - 2) := by
      have : N * 0 + (N - 1) * (Sig / VN) = (N - 1) * (Sig / VN) := by ring
      rw [this]
      field_simp [hq_pos.ne', h2N2.ne']
    rw [hfrac]
    have hsq : Real.sqrt (VN / (2 * k)) = 1 + 1 / (2 * N - 2) := by
      change Real.sqrt (2 * k * (1 + 1 / (2 * N - 2)) ^ 2 / (2 * k)) = 1 + 1 / (2 * N - 2)
      have : 2 * k * (1 + 1 / (2 * N - 2)) ^ 2 / (2 * k) = (1 + 1 / (2 * N - 2)) ^ 2 := by
        field_simp [(by linarith : (2 * k : ℝ) ≠ 0)]
      rw [this, Real.sqrt_sq hrat_pos.le]
    rw [hsq]; ring
  have hphi : Phi Sig 0 sz k VN = sz * Real.sqrt Sig / (2 * N - 1) := by
    unfold Phi cfun gfun
    rw [show Sig - 2 * 0 * VN = Sig by ring]
    have hdiv : 2 * k / VN = ((2 * N - 2) / (2 * N - 1)) ^ 2 := by
      change 2 * k / (2 * k * (1 + 1 / (2 * N - 2)) ^ 2) = _
      rw [hrat_eq]
      field_simp [(by linarith : (2 * k : ℝ) ≠ 0), h2N2.ne', h2N1.ne']
    rw [hdiv, Real.sqrt_sq (by positivity)]
    have : 1 - (2 * N - 2) / (2 * N - 1) = 1 / (2 * N - 1) := by
      field_simp [h2N1.ne']; ring
    rw [this]; ring
  refine ⟨hV_gt, hroot, hphi, ?_⟩
  rw [hphi]
  unfold piN
  field_simp [hNpos.ne', h2N1.ne']

/-! ## Exact Witness 5 semantic witnesses (`Σ = 1, a = 3/10, σ_z = 1, k = 1/20, f = 1/5`) -/

theorem w5_params : CapParams 1 (3 / 10) 1 (1 / 20) where
  ha := by norm_num
  hsz := by norm_num
  hk := by norm_num
  hSig := by norm_num

/-- Witness 5: exact rational bracketing `Φ(0.160) < 0.20 < Φ(0.161)` (floor `V_comm ≈ 0.160384`). -/
theorem witness5_phi_brackets_fee :
    Phi 1 (3 / 10) 1 (1 / 20) (16 / 100) < 1 / 5 ∧
      1 / 5 < Phi 1 (3 / 10) 1 (1 / 20) (161 / 1000) := by
  unfold Phi cfun gfun
  constructor
  · -- √(0.904) * (1 - √(5/8)) < 1/5
    have hs1 : Real.sqrt (1 - 2 * (3 / 10) * (16 / 100)) = Real.sqrt (904 / 1000) := by norm_num
    have hs2 : Real.sqrt (2 * (1 / 20) / (16 / 100)) = Real.sqrt (5 / 8) := by norm_num
    rw [one_mul, hs1, hs2]
    have h1 : Real.sqrt (904 / 1000) < 951 / 1000 := by
      calc Real.sqrt (904 / 1000) < Real.sqrt ((951 / 1000) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 951 / 1000 := Real.sqrt_sq (by norm_num)
    have h2 : (790 / 1000 : ℝ) < Real.sqrt (5 / 8) := by
      calc (790 / 1000 : ℝ) = Real.sqrt ((790 / 1000) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (5 / 8) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [Real.sqrt_nonneg (904 / 1000)]
  · -- √(0.9034) * (1 - √(100/161)) > 1/5
    have hs1 : Real.sqrt (1 - 2 * (3 / 10) * (161 / 1000)) = Real.sqrt (9034 / 10000) := by norm_num
    have hs2 : Real.sqrt (2 * (1 / 20) / (161 / 1000)) = Real.sqrt (100 / 161) := by norm_num
    rw [one_mul, hs1, hs2]
    have h1 : (950 / 1000 : ℝ) < Real.sqrt (9034 / 10000) := by
      calc (950 / 1000 : ℝ) = Real.sqrt ((950 / 1000) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (9034 / 10000) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt (100 / 161) < 789 / 1000 := by
      calc Real.sqrt (100 / 161) < Real.sqrt ((789 / 1000) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 789 / 1000 := Real.sqrt_sq (by norm_num)
    nlinarith

/-- Witness 5: fee `f = 1/5` is strictly below the collapse peak `F_c` (since `Φ(1/2) > 1/5`). -/
theorem witness5_below_collapse :
    1 / 5 < Phi 1 (3 / 10) 1 (1 / 20) (vcrit 1 (3 / 10) (1 / 20)) := by
  have hmid : (1 / 5 : ℝ) < Phi 1 (3 / 10) 1 (1 / 20) (1 / 2) := by
    unfold Phi cfun gfun
    have hs1 : Real.sqrt (1 - 2 * (3 / 10) * (1 / 2)) = Real.sqrt (7 / 10) := by norm_num
    have hs2 : Real.sqrt (2 * (1 / 20) / (1 / 2)) = Real.sqrt (1 / 5) := by norm_num
    rw [one_mul, hs1, hs2]
    have h1 : (8 / 10 : ℝ) < Real.sqrt (7 / 10) := by
      calc (8 / 10 : ℝ) = Real.sqrt ((8 / 10) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (7 / 10) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt (1 / 5) < 1 / 2 := by
      calc Real.sqrt (1 / 5) < Real.sqrt ((1 / 2) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    nlinarith
  have hle := Phi_le_Fc w5_params (V := 1 / 2) (by unfold Vmax; constructor <;> norm_num)
  linarith

/-- Witness 5: exact rational bracketing of the monopoly root `V_1 = v_crit ∈ (0.65, 0.66)`
and duopoly root `V_2 ∈ (0.20, 0.21)`. -/
theorem witness5_equilibrium_brackets :
    hN 1 (3 / 10) (1 / 20) 1 (65 / 100) < 0 ∧
      0 < hN 1 (3 / 10) (1 / 20) 1 (66 / 100) ∧
      hN 1 (3 / 10) (1 / 20) 2 (20 / 100) < 0 ∧
      0 < hN 1 (3 / 10) (1 / 20) 2 (21 / 100) := by
  unfold hN qfun
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- h_1(0.65) < 0: √(6.5) < 1 + 0.61/(0.65*0.6) = 1 + 61/39 = 100/39
    have hq : ((1 : ℝ) - 2 * (3 / 10) * (65 / 100)) / (65 / 100) /
        (2 * (1 * (3 / 10) + (1 - 1) * (((1 : ℝ) - 2 * (3 / 10) * (65 / 100)) / (65 / 100)))) =
        61 / 39 := by norm_num
    have hs : ((65 / 100 : ℝ) / (2 * (1 / 20))) = (13 / 2 : ℝ) := by norm_num
    rw [hq, hs]
    have hlt : Real.sqrt (13 / 2) < 100 / 39 := by
      calc Real.sqrt (13 / 2) < Real.sqrt ((100 / 39) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 100 / 39 := Real.sqrt_sq (by norm_num)
    linarith
  · -- h_1(0.66) > 0: √(6.6) > 1 + 0.604/(0.66*0.6) = 1 + 151/99 = 250/99
    have hq : ((1 : ℝ) - 2 * (3 / 10) * (66 / 100)) / (66 / 100) /
        (2 * (1 * (3 / 10) + (1 - 1) * (((1 : ℝ) - 2 * (3 / 10) * (66 / 100)) / (66 / 100)))) =
        151 / 99 := by norm_num
    have hs : ((66 / 100 : ℝ) / (2 * (1 / 20))) = (33 / 5 : ℝ) := by norm_num
    rw [hq, hs]
    have hgt : (250 / 99 : ℝ) < Real.sqrt (33 / 5) := by
      calc (250 / 99 : ℝ) = Real.sqrt ((250 / 99) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (33 / 5) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · -- h_2(0.20) < 0
    have hq : ((1 : ℝ) - 2 * (3 / 10) * (20 / 100)) / (20 / 100) /
        (2 * (2 * (3 / 10) + (2 - 1) * (((1 : ℝ) - 2 * (3 / 10) * (20 / 100)) / (20 / 100)))) =
        11 / 25 := by norm_num
    have hs : ((20 / 100 : ℝ) / (2 * (1 / 20))) = (2 : ℝ) := by norm_num
    rw [hq, hs]
    have hlt : Real.sqrt 2 < 36 / 25 := by
      calc Real.sqrt 2 < Real.sqrt ((36 / 25) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 36 / 25 := Real.sqrt_sq (by norm_num)
    linarith
  · -- h_2(0.21) > 0
    have hq : ((1 : ℝ) - 2 * (3 / 10) * (21 / 100)) / (21 / 100) /
        (2 * (2 * (3 / 10) + (2 - 1) * (((1 : ℝ) - 2 * (3 / 10) * (21 / 100)) / (21 / 100)))) =
        437 / 1000 := by norm_num
    have hs : ((21 / 100 : ℝ) / (2 * (1 / 20))) = (21 / 10 : ℝ) := by norm_num
    rw [hq, hs]
    have hgt : (1437 / 1000 : ℝ) < Real.sqrt (21 / 10) := by
      calc (1437 / 1000 : ℝ) = Real.sqrt ((1437 / 1000) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (21 / 10) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- Witness 5: `a = 0, N = 2` CAP.5 specialization (`V_2 = 9/40`, `Φ(V_2) = 1/3`, `π_2 = 1/6`). -/
theorem witness5_cap5_a_zero :
    hN 1 0 (1 / 20) 2 (9 / 40) = 0 ∧
      Phi 1 0 1 (1 / 20) (9 / 40) = 1 / 3 ∧
      Phi 1 0 1 (1 / 20) (9 / 40) / 2 = 1 / 6 := by
  have hc := cap5_closed_form_a_zero (Sig := 1) (sz := 1) (k := 1 / 20) (N := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases hc with ⟨_, hr, hp, hpf⟩
  refine ⟨?_, ?_, ?_⟩
  · convert hr using 1; norm_num
  · convert hp using 1 <;> norm_num
  · convert hpf using 1 <;> norm_num

/-- Witness 5: concrete decoupled cost-floor gap positivity at `V = 1/2`. -/
theorem witness5_decoupled_gap_pos :
    0 < (1 / 2 : ℝ) -
      2 * (Phi 1 (3 / 10) 1 (1 / 20) (1 / 2) + (1 / 20) * Topt (cfun 1 (3 / 10) 1 (1 / 2)) (1 / 2) (1 / 20)) /
        Topt (cfun 1 (3 / 10) 1 (1 / 2)) (1 / 2) (1 / 20) := by
  have hc : 0 < cfun 1 (3 / 10) 1 (1 / 2) := by
    unfold cfun; rw [one_mul]; exact Real.sqrt_pos.mpr (by norm_num)
  exact (cap0_decoupled_cost_floor_gap (by norm_num) (by norm_num) hc).2

/-- Witness 5: exact 5-slack identity sanity witness with `N = 2` insiders. -/
theorem witness5_five_slack_fin2 :
    (1 / 10 : ℝ) ≤ Phi 1 (3 / 10) 1 (1 / 20) (1 / 2) := by
  let m : Fin 2 → ℝ := fun _ => 1 / 4
  let q : Fin 2 → ℝ := fun _ => 1 / 4
  let T : Fin 2 → ℝ := fun _ => 1
  let V : ℝ := 1 / 2
  apply cap0_floor_of_five_slack (s := Finset.univ) m q T 1 (3 / 10) 1 (1 / 20) V (1 / 10)
    (by norm_num) (by norm_num)
    (fun i _ => by norm_num)
    (by simp [T])
  · -- mTot = 1/2 ≤ √(7/10)
    have hsum : ∑ i : Fin 2, m i = 1 / 2 := by norm_num [m]
    rw [hsum]
    unfold cfun; rw [one_mul]
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - 2 * (3 / 10) * (1 / 2)) := Real.sqrt_le_sqrt (by norm_num)
  · intro i _; norm_num [m, q, V]
  · -- Pi = 2 * (1/4 - 1/8) - (1/20) * 2 = 3/20 ≥ 1/10
    norm_num [m, q, T]

end

/-! ## Axiom audits -/

#print axioms CapParams.Sig_pos
#print axioms CapParams.two_k_lt_Vmax
#print axioms psi_amgm_identity
#print axioms psi_le_m_gfun
#print axioms psi_eq_m_gfun_iff
#print axioms psi_neg_le
#print axioms psi_zero_lt
#print axioms psi_le_zero_of_V_le_two_k
#print axioms engel_cauchy_schwarz
#print axioms cap0_five_slack_identity
#print axioms cap0_floor_of_five_slack
#print axioms cap0_decoupled_cost_floor_gap
#print axioms optimal_capacity_to_slope_ratio
#print axioms cap0_V_inf_two_k_floor
#print axioms cap0_a_zero_closed_form_floor
#print axioms PhiTilde_eq_Phi_sq
#print axioms PhiTilde_hasDerivAt
#print axioms wcrit_cube_eq
#print axioms vcrit_cube_eq
#print axioms wcrit_mem_Ioo
#print axioms vcrit_mem_Ioo
#print axioms Phi_strictMonoOn_left
#print axioms Phi_strictAntiOn_right
#print axioms Phi_le_Fc
#print axioms Phi_lt_Fc_of_ne
#print axioms Fc_pos
#print axioms no_informative_profile_of_F_gt_Fc
#print axioms Phi_nonpos_of_noninformative
#print axioms Phi_zero_strictMonoOn
#print axioms hN_strictMonoOn
#print axioms hN_two_k_neg
#print axioms hN_Vmax_pos
#print axioms hN_existsUnique_root
#print axioms hN_strictMono_N
#print axioms V_N_strictAnti_N
#print axioms V_N_tendsto_two_k
#print axioms cap1_prime_symmetry
#print axioms cap2_equilibrium_profit_eq_Phi_div_N
#print axioms cap3_monopoly_eq_vcrit
#print axioms cap4_free_entry_exact_attainment_iff
#print axioms cap5_closed_form_a_zero
#print axioms witness5_phi_brackets_fee
#print axioms witness5_below_collapse
#print axioms witness5_equilibrium_brackets
#print axioms witness5_cap5_a_zero
#print axioms witness5_decoupled_gap_pos
#print axioms witness5_five_slack_fin2

end Wave39LawIVCapCore
