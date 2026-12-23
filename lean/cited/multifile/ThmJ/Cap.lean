import Fama.ThmJ.Base
import Fama.ThmJ.Equilibrium
import Fama.ThmJ.Limit
import Fama.ThmJ.Lemma3
import Fama.ThmJ.Staircase
import Fama.ThmJ.Phi
import Fama.ThmJ.Mandate
import Fama.ThmJ.MandateUniq

/-!
# Theorem CAP (= Theorem J, E1–E6): capstone

CAP.1 = E1 (+E1′), CAP.2 = E2, CAP.3 = E3, CAP.4 = E4, CAP.5 = E5 (`a = 0`), CAP.6 = E6.
Each `CAP.i` is a single self-contained theorem with the paper's explicit hypotheses
(`a>0`, `σ_z>0`, `k>0`, `Σ>4ak`; `Par Sig a sz k` bundles exactly these), proved by invoking
the finite-dimensional theorems of `Fama.ThmJ.*`.  See `fidelity_parts/FIDELITY_O.md`.
-/
namespace Fama.ThmJ.Cap

open Set Filter Topology Fama.ThmJ Fama.ThmJ.Mandate Fama.ThmJ.MandateUniq

noncomputable section

/-- Existence of a family of roots indexed by `ℕ` (choice from E1). -/
theorem exists_roots {Sig a sz k : ℝ} (h : Par Sig a sz k) :
    ∃ V : ℕ → ℝ, Roots Sig a sz k V := by
  classical
  refine ⟨fun n => if hn : 1 ≤ (n : ℝ) then
    Classical.choose (E1_existsUnique h.ha h.hk h.hSig hn).exists else 0, h, ?_, ?_⟩
  · intro N hN
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    simp only [dif_pos hn]
    exact (Classical.choose_spec (E1_existsUnique h.ha h.hk h.hSig hn).exists).2
  · intro N hN
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    simp only [dif_pos hn]
    exact (Classical.choose_spec (E1_existsUnique h.ha h.hk h.hSig hn).exists).1

/-- **Theorem CAP.1 (= E1, E1′).**  Hypotheses `a>0, σ_z>0, k>0, Σ>4ak`.
(i) for every `N ≥ 1` the equation `h_N(V)=0` has exactly one root in `(2k, Σ/2a)`, and every
root in `(0, Σ/2a]` lies there; (ii) roots strictly decrease in `N`; (iii) the `ℕ`-indexed
roots form a (unique) family `V_N`, `V_1 = v_crit`, strictly decreasing, `V_N > 2k`,
`V_N → 2k`; (iv) CAP.1′: identical `k` ⇒ every interior best-response profile is symmetric. -/
theorem CAP1 {Sig a sz k : ℝ} (h : Par Sig a sz k) :
    (∀ N : ℝ, 1 ≤ N →
      ∃! V : ℝ, V ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k N V = 0) ∧
    (∀ N : ℝ, 1 ≤ N → ∀ V ∈ Ioc 0 (Sig / (2 * a)), hN Sig a k N V = 0 →
      V ∈ Ioo (2 * k) (Sig / (2 * a))) ∧
    (∀ N₁ N₂ : ℝ, 1 ≤ N₁ → N₁ < N₂ → ∀ V₁ V₂ : ℝ,
      V₁ ∈ Ioo (2 * k) (Sig / (2 * a)) → hN Sig a k N₁ V₁ = 0 →
      V₂ ∈ Ioo (2 * k) (Sig / (2 * a)) → hN Sig a k N₂ V₂ = 0 → V₂ < V₁) ∧
    (∃ V : ℕ → ℝ, Roots Sig a sz k V ∧
      (∀ W : ℕ → ℝ, Roots Sig a sz k W → ∀ n : ℕ, 1 ≤ n → W n = V n) ∧
      V 1 = vcrit Sig a k ∧ (∀ n : ℕ, 1 ≤ n → 2 * k < V n ∧ V (n + 1) < V n) ∧
      Tendsto V atTop (𝓝 (2 * k))) ∧
    (∀ (ι : Type) (q lam u : ℝ), 0 ≤ q → 0 < lam → ∀ β T : ι → ℝ, (∀ i, 0 < β i) →
      (∀ i, 0 < a + q - lam * β i) → (∀ i, T i = u * β i) →
      (∀ i, T i = β i + lam * β i ^ 2 / (2 * (a + q - lam * β i))) →
      ∀ i j, β i = β j ∧ T i = T j ∧ lam * β i = lam * β j) := by
  have ha := h.ha; have hk := h.hk; have hS := h.hSig
  refine ⟨fun N hN => E1_existsUnique ha hk hS hN,
    fun N hN V hV h0 => E1_root_localised ha hk hS hN hV h0,
    fun N₁ N₂ h1 h12 V₁ V₂ hV₁ e₁ hV₂ e₂ => E1_V_strictAnti_N ha hk hS h1 h12 hV₁ e₁ hV₂ e₂,
    ?_, ?_⟩
  · obtain ⟨V, R⟩ := exists_roots h
    refine ⟨V, R, ?_, R.V_one, fun n hn => ⟨(R.dom n hn).1, R.V_succ_lt hn⟩, ?_⟩
    · intro W RW n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (E1_existsUnique ha hk hS hn').unique ⟨RW.dom n hn, RW.root n hn⟩
        ⟨R.dom n hn, R.root n hn⟩
    · exact Limit.tendsto_nat ha hk hS V (fun n hn => ⟨R.dom n hn, R.root n hn⟩)
  · intro ι q lam u hq hlam β T hβ hpos hT hBR
    exact Limit.E1_prime_symmetric a q lam u ha hq hlam β T hβ hpos hT hBR

/-- **Theorem CAP.2 (= E2): equilibrium profit lies on the envelope.**  For every `N ≥ 1` and the
root `V` of `h_N` in `(2k, Σ/2a)`: the Bayesian pricing/consistency identities hold
(`bV = c(V)`, `λ = bV/σ_z²`, `b = Nβ`, Riccati), `T/β = √(V/2k) > 1`, the first-order identity
`u = 1 + λβ/(2a')`, and the per-insider profit equals `Φ(V)/N > 0`, with `Φ(V) ≤ F_c`. -/
theorem CAP2 {Sig a sz k : ℝ} (h : Par Sig a sz k) {N : ℝ} (hN1 : 1 ≤ N) :
    ∃! V : ℝ, V ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k N V = 0 ∧
      (Tfun Sig a sz k N V / betafun Sig a sz N V = Real.sqrt (V / (2 * k)) ∧
        1 < Real.sqrt (V / (2 * k))) ∧
      Real.sqrt (V / (2 * k)) =
        1 + lamfun Sig a sz V * betafun Sig a sz N V /
          (2 * (a + (N - 1) * (lamfun Sig a sz V * betafun Sig a sz N V))) ∧
      (betafun Sig a sz N V - betafun Sig a sz N V ^ 2 / (2 * Tfun Sig a sz k N V)) * V
          - k * Tfun Sig a sz k N V = Phi Sig a sz k V / N ∧
      0 < Phi Sig a sz k V / N ∧ Phi Sig a sz k V ≤ Phi Sig a sz k (vcrit Sig a k) := by
  have ha := h.ha; have hk := h.hk; have hS := h.hSig; have hsz := h.hsz
  obtain ⟨V, ⟨hV, h0⟩, hu⟩ := E1_existsUnique ha hk hS hN1
  have hlt : 2 * a * V < Sig := by
    have := hV.2
    rw [lt_div_iff₀ (by linarith)] at this; linarith
  have hN0 : 0 < N := by linarith
  refine ⟨V, ⟨hV, h0, lemma3_u ha hsz hk hN1 hV, (E1_u_identity ha hsz hk hN1 hV h0).1,
    E2_profit ha hsz hk hN1 hV, div_pos (Phi_pos h hV.1 hlt) hN0,
    Phi_le_Fc h hV.1.le hlt⟩, ?_⟩
  rintro W ⟨hW, h0W, -⟩
  exact hu W ⟨hW, h0W⟩

/-- **Theorem CAP.3 (= E3): monopoly at the peak.**  The `N = 1` equilibrium error `V₁` is the
unique critical point of `Φ` on `(2k, Σ/2a)`, equals `v_crit`, `Φ` strictly increases before it
and strictly decreases after it, so the monopoly profit `Φ(V₁) = F_c` is the maximum of `Φ`
(`F_c = max Φ`, attained only at `v_crit`). -/
theorem CAP3 {Sig a sz k : ℝ} (h : Par Sig a sz k) :
    (∃! V : ℝ, V ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k 1 V = 0 ∧
        HasDerivAt (Phi Sig a sz k) 0 V) ∧
    (∀ V : ℝ, V ∈ Ioo (2 * k) (Sig / (2 * a)) → hN Sig a k 1 V = 0 → V = vcrit Sig a k) ∧
    (2 * k < vcrit Sig a k ∧ vcrit Sig a k < Sig / (2 * a)) ∧
    StrictMonoOn (Phi Sig a sz k) (Icc (2 * k) (vcrit Sig a k)) ∧
    (∀ V₂ : ℝ, 2 * a * V₂ < Sig → StrictAntiOn (Phi Sig a sz k) (Icc (vcrit Sig a k) V₂)) ∧
    (∀ V : ℝ, 2 * k ≤ V → 2 * a * V < Sig →
      Phi Sig a sz k V ≤ Phi Sig a sz k (vcrit Sig a k)) ∧
    0 < Phi Sig a sz k (vcrit Sig a k) := by
  have ha := h.ha; have hk := h.hk; have hS := h.hSig; have hsz := h.hsz
  have hvl : 2 * a * vcrit Sig a k < Sig := by
    have := vcrit_lt h; exact this
  refine ⟨E3_V1_unique_critical ha hk hsz hS, ?_, ⟨two_k_lt_vcrit h, ?_⟩,
    Phi_strictMonoOn h, fun V₂ hV₂ => Phi_strictAntiOn h hV₂,
    fun V hV hV2 => Phi_le_Fc h hV hV2, Phi_pos h (two_k_lt_vcrit h) hvl⟩
  · intro V hV h0
    exact root_one_eq_vcrit h (by linarith [hV.1]) h0
  · rw [lt_div_iff₀ (by linarith)]; linarith

/-- **Theorem CAP.4 (= E4): free-entry staircase and exact gap.**  Given the root family
`V_N` (CAP.1), `π_N = Φ(V_N)/N` is strictly decreasing, positive, `π_1 = F_c`; for every
`0 < f ≤ F_c` the equilibrium number of insiders `N*(f)` (largest `N` with `π_N ≥ f`; entry
when indifferent) is unique and `V_eq(f) = V_{N*(f)}`; `V_eq` is constant (= `V_N`) on each cell
`(π_{N+1}, π_N]`, jumps down at `π_{N+1}`, is nondecreasing in `f`; and with total cost `F = N f`
the gap `V_eq(f) − v*(N f) ≥ 0` with equality iff `f = π_N`. -/
theorem CAP4 {Sig a sz k : ℝ} (h : Par Sig a sz k) {V : ℕ → ℝ}
    (hV : ∀ n : ℕ, 1 ≤ n → V n ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k (n : ℝ) (V n) = 0) :
    (piN Sig a sz k V 1 = Phi Sig a sz k (vcrit Sig a k) ∧
      ∀ N : ℕ, 1 ≤ N → 0 < piN Sig a sz k V N ∧
        piN Sig a sz k V (N + 1) < piN Sig a sz k V N) ∧
    (∀ f : ℝ, 0 < f → f ≤ Phi Sig a sz k (vcrit Sig a k) →
      (∃! N : ℕ, IsGreatest (entrySet Sig a sz k V f) N) ∧
      (1 ≤ Nstar Sig a sz k V f ∧
        piN Sig a sz k V (Nstar Sig a sz k V f + 1) < f ∧
        f ≤ piN Sig a sz k V (Nstar Sig a sz k V f)) ∧
      Veq Sig a sz k V f = V (Nstar Sig a sz k V f) ∧
      (0 ≤ Veq Sig a sz k V f - vstar Sig a sz k (Nstar Sig a sz k V f * f) ∧
        (Veq Sig a sz k V f - vstar Sig a sz k (Nstar Sig a sz k V f * f) = 0 ↔
          f = piN Sig a sz k V (Nstar Sig a sz k V f)))) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ f : ℝ, piN Sig a sz k V (N + 1) < f → f ≤ piN Sig a sz k V N →
      Veq Sig a sz k V f = V N ∧ Veq Sig a sz k V (piN Sig a sz k V (N + 1)) = V (N + 1) ∧
        V (N + 1) < V N) ∧
    (∀ f g : ℝ, 0 < f → f ≤ g → g ≤ Phi Sig a sz k (vcrit Sig a k) →
      Veq Sig a sz k V f ≤ Veq Sig a sz k V g) := by
  have R : Roots Sig a sz k V := ⟨h, fun N hN => (hV N hN).2, fun N hN => (hV N hN).1⟩
  refine ⟨⟨R.pi_one, fun N hN => ⟨R.pi_pos hN, R.pi_succ_lt hN⟩⟩, ?_, ?_, ?_⟩
  · intro f hf hfc
    exact ⟨R.existsUnique_Nstar hf hfc, R.cell_of_Nstar hf hfc,
      rfl, R.Veq_gap hf hfc⟩
  · intro N hN f h1 h2
    obtain ⟨a1, a2, a3⟩ := R.Veq_jump hN h1 h2
    exact ⟨a3, a1, a2⟩
  · intro f g hf hfg hgc
    exact R.Veq_mono hf hfg hgc

/-- **Theorem CAP.5 (= E5, `a = 0`): closed form.**  For `Σ>0, σ_z>0, k>0`, `N ≥ 2`:
every positive root of `h_N` (with `a=0`) is `V_N = 2k(1+1/(2N−2))²`; `Φ(V_N)=σ_z√Σ/(2N−1)`;
`π_N = σ_z√Σ/(N(2N−1))`; `Φ` is strictly increasing on `[2k,∞)` and `v*(Nπ_N) = V_N`
`= 2k/(1 − F_N/(σ_z√Σ))²` with `F_N = σ_z√Σ/(2N−1)`. -/
theorem CAP5 {Sig sz k : ℝ} (hSig : 0 < Sig) (hsz : 0 < sz) (hk : 0 < k) {N : ℝ} (hN2 : 2 ≤ N) :
    (∀ V : ℝ, 0 < V → hN Sig 0 k N V = 0 → V = 2 * k * (1 + 1 / (2 * N - 2)) ^ 2) ∧
    Phi Sig 0 sz k (2 * k * (1 + 1 / (2 * N - 2)) ^ 2) = sz * Real.sqrt Sig / (2 * N - 1) ∧
    Phi Sig 0 sz k (2 * k * (1 + 1 / (2 * N - 2)) ^ 2) / N =
      sz * Real.sqrt Sig / (N * (2 * N - 1)) ∧
    StrictMonoOn (Phi Sig 0 sz k) (Ici (2 * k)) ∧
    (vstar Sig 0 sz k (N * (Phi Sig 0 sz k (2 * k * (1 + 1 / (2 * N - 2)) ^ 2) / N)) =
        2 * k * (1 + 1 / (2 * N - 2)) ^ 2 ∧
      2 * k * (1 + 1 / (2 * N - 2)) ^ 2 =
        2 * k / (1 - (sz * Real.sqrt Sig / (2 * N - 1)) / (sz * Real.sqrt Sig)) ^ 2) :=
  ⟨fun _ hV hr => a0_root hSig hk hN2 hV hr, a0_Phi hSig hk hN2, a0_pi hSig hk hN2,
    a0_Phi_strictMonoOn hSig hsz hk, a0_vstar hSig hsz hk hN2⟩

/-- **Theorem CAP.6 (= E6): the slope mandate attains `v*(f)` uniquely.**  For `0 < f < F_c`:
the mandate `(β̄, λ̄)` with the optimal capacity `T*` is consistent (Lemma 1), gives error exactly
`v*(f) ∈ (2k, v_crit)`, trading profit `P(β̄,T*) = f`, `(β̄,T*)` is the unique global maximiser of
`P` over `{β ≥ β̄} × {T>0}`; with payment `s ≥ ε > 0` the net payoff is `s>0` (robust to
compliance cost `c0<ε`); at `s = 0` it is a knife-edge; mandating `β̄(f+ε)` gives `v*(f+ε)>v*(f)`
with rent `ε`; and every consistent best response under the mandate equals `(λ̄, β̄, T*)`,
so `V = v*(f)` is the unique equilibrium outcome. -/
theorem CAP6 {Sig a sz k f : ℝ} (h : Par Sig a sz k) (hf0 : 0 < f)
    (hfc : f < Phi Sig a sz k (vcrit Sig a k)) :
    (2 * k < vs Sig a sz k f ∧ vs Sig a sz k f < vcrit Sig a k ∧
      Phi Sig a sz k (vs Sig a sz k f) = f) ∧
    ((betab Sig a sz k f * vs Sig a sz k f) ^ 2 / sz ^ 2 = Sig - 2 * a * vs Sig a sz k f) ∧
    (∀ V : ℝ, 0 < V → (betab Sig a sz k f * V) ^ 2 / sz ^ 2 = Sig - 2 * a * V →
      V = vs Sig a sz k f) ∧
    Sbar Sig a sz k f / (2 * (a + lambar Sig a sz k f * betab Sig a sz k f))
      = vs Sig a sz k f ∧
    mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
      (Tstar Sig a sz k f) = f ∧
    (∀ β T : ℝ, betab Sig a sz k f ≤ β → 0 < T →
      mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) β T ≤ f ∧
      (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) β T = f →
        β = betab Sig a sz k f ∧ T = Tstar Sig a sz k f)) ∧
    (∀ s ε c0 : ℝ, 0 < ε → ε ≤ s → c0 < ε →
      netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
        (Tstar Sig a sz k f)) f s 0 = s ∧ 0 < s ∧
      0 < netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
        (Tstar Sig a sz k f)) f s c0) ∧
    (∀ c0 : ℝ, 0 < c0 →
      netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
        (Tstar Sig a sz k f)) f 0 0 = 0 ∧
      netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
        (Tstar Sig a sz k f)) f 0 c0 < 0) ∧
    (∀ ε : ℝ, 0 < ε → f + ε < Phi Sig a sz k (vcrit Sig a k) →
      mpay a k (Sbar Sig a sz k (f + ε)) (lambar Sig a sz k (f + ε)) (betab Sig a sz k (f + ε))
        (Tstar Sig a sz k (f + ε)) - f = ε ∧ vs Sig a sz k f < vs Sig a sz k (f + ε)) ∧
    (∀ lam β T : ℝ, FixedPt Sig a sz k (betab Sig a sz k f) lam β T →
      lam = lambar Sig a sz k f ∧ β = betab Sig a sz k f ∧ T = Tstar Sig a sz k f) := by
  have hE := E6_ab h hf0 hfc (vs Sig a sz k f) rfl
  obtain ⟨hfl, hric, huniq, -, hvar, hprof, hmax⟩ := hE
  refine ⟨hfl, hric, huniq, hvar, hprof, hmax, ?_, ?_, ?_, ?_⟩
  · intro s ε c0 hε hs hc0
    exact E6_net h hf0 hfc _ rfl hε hs hc0
  · intro c0 hc0
    exact E6_knife h hf0 hfc _ rfl hc0
  · intro ε hε hfe
    obtain ⟨-, b, c⟩ := E6_nosubsidy h hf0 hε hfe _ rfl
    exact ⟨b, c⟩
  · intro lam β T hfp
    exact E6_unique h hf0 hfc hfp

/-! ## Closed statements, for the capstone -/

/-- Closed statement of `CAP1`. -/
def CAP1Stmt (Sig a sz k : ℝ) : Prop :=
  ∀ (h : Par Sig a sz k),
    (∀ N : ℝ, 1 ≤ N →
      ∃! V : ℝ, V ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k N V = 0) ∧
    (∀ N : ℝ, 1 ≤ N → ∀ V ∈ Ioc 0 (Sig / (2 * a)), hN Sig a k N V = 0 →
      V ∈ Ioo (2 * k) (Sig / (2 * a))) ∧
    (∀ N₁ N₂ : ℝ, 1 ≤ N₁ → N₁ < N₂ → ∀ V₁ V₂ : ℝ,
      V₁ ∈ Ioo (2 * k) (Sig / (2 * a)) → hN Sig a k N₁ V₁ = 0 →
      V₂ ∈ Ioo (2 * k) (Sig / (2 * a)) → hN Sig a k N₂ V₂ = 0 → V₂ < V₁) ∧
    (∃ V : ℕ → ℝ, Roots Sig a sz k V ∧
      (∀ W : ℕ → ℝ, Roots Sig a sz k W → ∀ n : ℕ, 1 ≤ n → W n = V n) ∧
      V 1 = vcrit Sig a k ∧ (∀ n : ℕ, 1 ≤ n → 2 * k < V n ∧ V (n + 1) < V n) ∧
      Tendsto V atTop (𝓝 (2 * k))) ∧
    (∀ (ι : Type) (q lam u : ℝ), 0 ≤ q → 0 < lam → ∀ β T : ι → ℝ, (∀ i, 0 < β i) →
      (∀ i, 0 < a + q - lam * β i) → (∀ i, T i = u * β i) →
      (∀ i, T i = β i + lam * β i ^ 2 / (2 * (a + q - lam * β i))) →
      ∀ i j, β i = β j ∧ T i = T j ∧ lam * β i = lam * β j) 

/-- Closed statement of `CAP2`. -/
def CAP2Stmt (Sig a sz k : ℝ) : Prop :=
  ∀ (h : Par Sig a sz k) {N : ℝ} (hN1 : 1 ≤ N),
    ∃! V : ℝ, V ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k N V = 0 ∧
      (Tfun Sig a sz k N V / betafun Sig a sz N V = Real.sqrt (V / (2 * k)) ∧
        1 < Real.sqrt (V / (2 * k))) ∧
      Real.sqrt (V / (2 * k)) =
        1 + lamfun Sig a sz V * betafun Sig a sz N V /
          (2 * (a + (N - 1) * (lamfun Sig a sz V * betafun Sig a sz N V))) ∧
      (betafun Sig a sz N V - betafun Sig a sz N V ^ 2 / (2 * Tfun Sig a sz k N V)) * V
          - k * Tfun Sig a sz k N V = Phi Sig a sz k V / N ∧
      0 < Phi Sig a sz k V / N ∧ Phi Sig a sz k V ≤ Phi Sig a sz k (vcrit Sig a k) 

/-- Closed statement of `CAP3`. -/
def CAP3Stmt (Sig a sz k : ℝ) : Prop :=
  ∀ (h : Par Sig a sz k),
    (∃! V : ℝ, V ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k 1 V = 0 ∧
        HasDerivAt (Phi Sig a sz k) 0 V) ∧
    (∀ V : ℝ, V ∈ Ioo (2 * k) (Sig / (2 * a)) → hN Sig a k 1 V = 0 → V = vcrit Sig a k) ∧
    (2 * k < vcrit Sig a k ∧ vcrit Sig a k < Sig / (2 * a)) ∧
    StrictMonoOn (Phi Sig a sz k) (Icc (2 * k) (vcrit Sig a k)) ∧
    (∀ V₂ : ℝ, 2 * a * V₂ < Sig → StrictAntiOn (Phi Sig a sz k) (Icc (vcrit Sig a k) V₂)) ∧
    (∀ V : ℝ, 2 * k ≤ V → 2 * a * V < Sig →
      Phi Sig a sz k V ≤ Phi Sig a sz k (vcrit Sig a k)) ∧
    0 < Phi Sig a sz k (vcrit Sig a k) 

/-- Closed statement of `CAP4`. -/
def CAP4Stmt (Sig a sz k : ℝ) : Prop :=
  ∀ (h : Par Sig a sz k) {V : ℕ → ℝ} (hV : ∀ n : ℕ, 1 ≤ n → V n ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k (n : ℝ) (V n) = 0),
    (piN Sig a sz k V 1 = Phi Sig a sz k (vcrit Sig a k) ∧
      ∀ N : ℕ, 1 ≤ N → 0 < piN Sig a sz k V N ∧
        piN Sig a sz k V (N + 1) < piN Sig a sz k V N) ∧
    (∀ f : ℝ, 0 < f → f ≤ Phi Sig a sz k (vcrit Sig a k) →
      (∃! N : ℕ, IsGreatest (entrySet Sig a sz k V f) N) ∧
      (1 ≤ Nstar Sig a sz k V f ∧
        piN Sig a sz k V (Nstar Sig a sz k V f + 1) < f ∧
        f ≤ piN Sig a sz k V (Nstar Sig a sz k V f)) ∧
      Veq Sig a sz k V f = V (Nstar Sig a sz k V f) ∧
      (0 ≤ Veq Sig a sz k V f - vstar Sig a sz k (Nstar Sig a sz k V f * f) ∧
        (Veq Sig a sz k V f - vstar Sig a sz k (Nstar Sig a sz k V f * f) = 0 ↔
          f = piN Sig a sz k V (Nstar Sig a sz k V f)))) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ f : ℝ, piN Sig a sz k V (N + 1) < f → f ≤ piN Sig a sz k V N →
      Veq Sig a sz k V f = V N ∧ Veq Sig a sz k V (piN Sig a sz k V (N + 1)) = V (N + 1) ∧
        V (N + 1) < V N) ∧
    (∀ f g : ℝ, 0 < f → f ≤ g → g ≤ Phi Sig a sz k (vcrit Sig a k) →
      Veq Sig a sz k V f ≤ Veq Sig a sz k V g) 

/-- Closed statement of `CAP5`. -/
def CAP5Stmt (Sig sz k : ℝ) : Prop :=
  ∀ (hSig : 0 < Sig) (hsz : 0 < sz) (hk : 0 < k) {N : ℝ} (hN2 : 2 ≤ N),
    (∀ V : ℝ, 0 < V → hN Sig 0 k N V = 0 → V = 2 * k * (1 + 1 / (2 * N - 2)) ^ 2) ∧
    Phi Sig 0 sz k (2 * k * (1 + 1 / (2 * N - 2)) ^ 2) = sz * Real.sqrt Sig / (2 * N - 1) ∧
    Phi Sig 0 sz k (2 * k * (1 + 1 / (2 * N - 2)) ^ 2) / N =
      sz * Real.sqrt Sig / (N * (2 * N - 1)) ∧
    StrictMonoOn (Phi Sig 0 sz k) (Ici (2 * k)) ∧
    (vstar Sig 0 sz k (N * (Phi Sig 0 sz k (2 * k * (1 + 1 / (2 * N - 2)) ^ 2) / N)) =
        2 * k * (1 + 1 / (2 * N - 2)) ^ 2 ∧
      2 * k * (1 + 1 / (2 * N - 2)) ^ 2 =
        2 * k / (1 - (sz * Real.sqrt Sig / (2 * N - 1)) / (sz * Real.sqrt Sig)) ^ 2) 

/-- Closed statement of `CAP6`. -/
def CAP6Stmt (Sig a sz k : ℝ) : Prop :=
  ∀ {f : ℝ} (h : Par Sig a sz k) (hf0 : 0 < f) (hfc : f < Phi Sig a sz k (vcrit Sig a k)),
    (2 * k < vs Sig a sz k f ∧ vs Sig a sz k f < vcrit Sig a k ∧
      Phi Sig a sz k (vs Sig a sz k f) = f) ∧
    ((betab Sig a sz k f * vs Sig a sz k f) ^ 2 / sz ^ 2 = Sig - 2 * a * vs Sig a sz k f) ∧
    (∀ V : ℝ, 0 < V → (betab Sig a sz k f * V) ^ 2 / sz ^ 2 = Sig - 2 * a * V →
      V = vs Sig a sz k f) ∧
    Sbar Sig a sz k f / (2 * (a + lambar Sig a sz k f * betab Sig a sz k f))
      = vs Sig a sz k f ∧
    mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
      (Tstar Sig a sz k f) = f ∧
    (∀ β T : ℝ, betab Sig a sz k f ≤ β → 0 < T →
      mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) β T ≤ f ∧
      (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) β T = f →
        β = betab Sig a sz k f ∧ T = Tstar Sig a sz k f)) ∧
    (∀ s ε c0 : ℝ, 0 < ε → ε ≤ s → c0 < ε →
      netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
        (Tstar Sig a sz k f)) f s 0 = s ∧ 0 < s ∧
      0 < netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
        (Tstar Sig a sz k f)) f s c0) ∧
    (∀ c0 : ℝ, 0 < c0 →
      netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
        (Tstar Sig a sz k f)) f 0 0 = 0 ∧
      netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
        (Tstar Sig a sz k f)) f 0 c0 < 0) ∧
    (∀ ε : ℝ, 0 < ε → f + ε < Phi Sig a sz k (vcrit Sig a k) →
      mpay a k (Sbar Sig a sz k (f + ε)) (lambar Sig a sz k (f + ε)) (betab Sig a sz k (f + ε))
        (Tstar Sig a sz k (f + ε)) - f = ε ∧ vs Sig a sz k f < vs Sig a sz k (f + ε)) ∧
    (∀ lam β T : ℝ, FixedPt Sig a sz k (betab Sig a sz k f) lam β T →
      lam = lambar Sig a sz k f ∧ β = betab Sig a sz k f ∧ T = Tstar Sig a sz k f) 

theorem CAP1_stmt (Sig a sz k : ℝ) : CAP1Stmt Sig a sz k := @CAP1 Sig a sz k

theorem CAP2_stmt (Sig a sz k : ℝ) : CAP2Stmt Sig a sz k := @CAP2 Sig a sz k

theorem CAP3_stmt (Sig a sz k : ℝ) : CAP3Stmt Sig a sz k := @CAP3 Sig a sz k

theorem CAP4_stmt (Sig a sz k : ℝ) : CAP4Stmt Sig a sz k := @CAP4 Sig a sz k

theorem CAP5_stmt (Sig sz k : ℝ) : CAP5Stmt Sig sz k := @CAP5 Sig sz k

theorem CAP6_stmt (Sig a sz k : ℝ) : CAP6Stmt Sig a sz k := @CAP6 Sig a sz k

/-- **Capstone: Theorem CAP.1–CAP.6 (= E1–E6 of Theorem J).**  All six statements,
each with its own explicit hypotheses (`Par` = `a>0, σ_z>0, k>0, Σ>4ak`; CAP.5 at `a=0`;
CAP.6 with `0<f<F_c`). -/
theorem capstone (Sig a sz k : ℝ) :
    CAP1Stmt Sig a sz k ∧ CAP2Stmt Sig a sz k ∧ CAP3Stmt Sig a sz k ∧ CAP4Stmt Sig a sz k ∧
      CAP5Stmt Sig sz k ∧ CAP6Stmt Sig a sz k :=
  ⟨CAP1_stmt Sig a sz k, CAP2_stmt Sig a sz k, CAP3_stmt Sig a sz k, CAP4_stmt Sig a sz k,
    CAP5_stmt Sig sz k, CAP6_stmt Sig a sz k⟩

end
end Fama.ThmJ.Cap
