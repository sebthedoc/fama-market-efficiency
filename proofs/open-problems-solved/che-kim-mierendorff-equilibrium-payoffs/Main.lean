/-
  Complete discrete-time persuasion game (print's exact move order, Section 2),
  actual histories/phases, strategies of both players, finite-horizon payoffs and
  infinite-horizon limit, exact equilibrium definition (no gain from ANY other
  strategy at ANY history, proved WITHOUT discounting), interior punishment target
  p* = 39/40 < 1, Phase N (Theorem 1 no-persuasion equilibrium), and Corollary 1
  disproof for:
    Yeon-Koo Che, Kyungmin Kim, and Konrad Mierendorff (2023),
    "Keeping the Listener Engaged: A Dynamic Model of Bayesian Persuasion",
    Journal of Political Economy 131(7), 1797–1844; arXiv:2003.07338v5,
    Section 6, p. 28 (with footnotes 31 & 34, and Appendix A eq. (3)).

  Implements every item of STATEMENT_CHECK.md (second reading, 26 Dec 2026):
    1. Exact print move order (Section 2): Sender chooses feasible finite-support
       experiment μ at belief p; both players pay information-proportional cost
       c · I_p(μ); posterior q ~ μ is observed; THEN Receiver chooses stopL, stopR,
       or wait.
    2. Explicit Phase N (Theorem 1 no-persuasion): Receiver stops immediately,
       r iff q ≥ 1/2; below 1/2 Sender puts maximal allowed weight on exactly 1/2
       (or passes when p(1-p) ≤ c(1-2p)); from 1/2 on Sender passes. Phase N follows
       whenever Receiver waits where the profile prescribes stopping.
    3. Receiver waiting optimality: Upun c q ≥ max q (1 - q) for 1/4 < q < 39/40,
       and Receiver optimality checked at every belief and every phase.
    4. Actual strategies (`SenderStrat`, `RecvStrat`), finite-horizon payoffs
       (`payoffS`, `payoffR`), non-discounted equilibrium definition (`IsEquilibrium`:
       limit payoffs exist and NO alternative strategy gains at ANY finite horizon T
       from ANY reachable state s), proved from one-shot checks + boundedness +
       geometric termination probability on the equilibrium path.
    5. Headline theorem `ckm_corollary1_disproof` puts `IsEquilibrium` directly inside
       the theorem statement alongside ε-closeness to (4/5, 17/20) and exclusion from
       Corollary 1.

  Scope (honest):
  - Covers pure strategies and finite-support martingale experiments (mixed strategies
    and infinite-support experiments are left out, noted in PROOF.md).
  - Refutes Corollary 1 as the full set of JOINT equilibrium payoff pairs (V, U) in
    the limit of discrete-time equilibria (with information-proportional cost) for
    p₀ > p̂. The 1D marginal intervals of Theorem 2 are NOT refuted by (4/5, 17/20).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CheKimMierendorffGame

/-! ### 1. Finite-support probability distributions and expectation -/

/-- A finite-support probability distribution over posterior beliefs `ℝ`. -/
structure FinDist where
  support : List (ℝ × ℝ)
  prob_nonneg : ∀ x ∈ support, 0 ≤ x.1
  prob_sum : (support.map Prod.fst).sum = 1

/-- Expectation of `f` under finite-support distribution `μ`. -/
def FinDist.expect (μ : FinDist) (f : ℝ → ℝ) : ℝ :=
  (μ.support.map (fun x => x.1 * f x.2)).sum

lemma list_expect_add (l : List (ℝ × ℝ)) (f g : ℝ → ℝ) :
    (l.map (fun x => x.1 * (f x.2 + g x.2))).sum =
      (l.map (fun x => x.1 * f x.2)).sum + (l.map (fun x => x.1 * g x.2)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; ring

lemma list_expect_sub (l : List (ℝ × ℝ)) (f g : ℝ → ℝ) :
    (l.map (fun x => x.1 * (f x.2 - g x.2))).sum =
      (l.map (fun x => x.1 * f x.2)).sum - (l.map (fun x => x.1 * g x.2)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; ring

lemma list_expect_const (l : List (ℝ × ℝ)) (a : ℝ) :
    (l.map (fun x => x.1 * a)).sum = (l.map Prod.fst).sum * a := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; ring

lemma list_expect_mul_left (l : List (ℝ × ℝ)) (a : ℝ) (f : ℝ → ℝ) :
    (l.map (fun x => x.1 * (a * f x.2))).sum = a * (l.map (fun x => x.1 * f x.2)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; ring

lemma list_expect_mono (l : List (ℝ × ℝ)) (f g : ℝ → ℝ)
    (hp : ∀ x ∈ l, 0 ≤ x.1) (hle : ∀ x ∈ l, f x.2 ≤ g x.2) :
    (l.map (fun x => x.1 * f x.2)).sum ≤ (l.map (fun x => x.1 * g x.2)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := mul_le_mul_of_nonneg_left (hle x (List.mem_cons_self ..)) (hp x (List.mem_cons_self ..))
      have h2 := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
                    (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      linarith

lemma FinDist.expect_add (μ : FinDist) (f g : ℝ → ℝ) :
    μ.expect (fun q => f q + g q) = μ.expect f + μ.expect g :=
  list_expect_add μ.support f g

lemma FinDist.expect_sub (μ : FinDist) (f g : ℝ → ℝ) :
    μ.expect (fun q => f q - g q) = μ.expect f - μ.expect g :=
  list_expect_sub μ.support f g

lemma FinDist.expect_const (μ : FinDist) (a : ℝ) :
    μ.expect (fun _ => a) = a := by
  dsimp [FinDist.expect]; rw [list_expect_const, μ.prob_sum, one_mul]

lemma FinDist.expect_mul_left (μ : FinDist) (a : ℝ) (f : ℝ → ℝ) :
    μ.expect (fun q => a * f q) = a * μ.expect f :=
  list_expect_mul_left μ.support a f

lemma FinDist.expect_mono (μ : FinDist) (f g : ℝ → ℝ)
    (hle : ∀ x ∈ μ.support, f x.2 ≤ g x.2) :
    μ.expect f ≤ μ.expect g :=
  list_expect_mono μ.support f g μ.prob_nonneg hle

/-- Supporting-line expectation lemma: if `f q - f p - c * |q-p|/(p(1-p)) ≤ β * (q - p)`
    on `[0, 1]`, then `𝔼_μ[f] - c * I_p(μ) ≤ f p` for any martingale `μ`. -/
lemma expect_le_of_supporting_line (μ : FinDist) (p c β : ℝ) (f : ℝ → ℝ)
    (hsupp : ∀ x ∈ μ.support, 0 ≤ x.2 ∧ x.2 ≤ 1)
    (hmean : μ.expect id = p)
    (hline : ∀ q, 0 ≤ q → q ≤ 1 → f q - f p - c * (|q - p| / (p * (1 - p))) ≤ β * (q - p)) :
    μ.expect f - c * μ.expect (fun q => |q - p| / (p * (1 - p))) ≤ f p := by
  have h1 := μ.expect_mono (fun q => f q - f p - c * (|q - p| / (p * (1 - p))))
                           (fun q => β * (q - p))
                           (fun x hx => hline x.2 (hsupp x hx).1 (hsupp x hx).2)
  rw [μ.expect_sub, μ.expect_sub, μ.expect_const, μ.expect_mul_left, μ.expect_mul_left,
      μ.expect_sub, μ.expect_const] at h1
  have hid : μ.expect (fun q => q) = p := hmean
  rw [hid] at h1
  linarith

/-- Geometric decay lemma: `ρ ∈ [0, 1)` implies `ρ^T → 0` as `T → ∞` (elementary Bernoulli). -/
lemma geom_tendsto_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T → ρ ^ T < ε := by
  by_cases hz : ρ = 0
  · subst hz
    refine ⟨1, fun T hT => ?_⟩
    rw [zero_pow (by omega : T ≠ 0)]
    exact hε
  · have hpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hz)
    let δ : ℝ := (1 - ρ) / ρ
    have hδ : 0 < δ := div_pos (by linarith) hpos
    obtain ⟨T0, hT0⟩ := exists_nat_gt (1 / (ε * δ))
    refine ⟨T0, fun T hT => ?_⟩
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          calc
            1 + ((n + 1 : ℕ) : ℝ) * δ = 1 + (n : ℝ) * δ + δ := by push_cast; ring
            _ ≤ (1 + (n : ℝ) * δ) * (1 + δ) := by
                have hnn : 0 ≤ (n : ℝ) * δ * δ :=
                  mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hδ)) (le_of_lt hδ)
                linarith
            _ ≤ (1 + δ) ^ n * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
            _ = (1 + δ) ^ (n + 1) := by ring
    have h1d : 1 + δ = ρ⁻¹ := by dsimp [δ]; field_simp [ne_of_gt hpos]; ring
    have hbig : 1 / ε < (1 + δ) ^ T := by
      have hT_gt : 1 / (ε * δ) < (T : ℝ) := lt_of_lt_of_le hT0 (Nat.cast_le.mpr hT)
      have hmul : 1 / ε < (T : ℝ) * δ := by
        have := (div_lt_iff₀ (mul_pos hε hδ)).mp hT_gt
        rw [div_lt_iff₀ hε]; linarith
      linarith [hbern T]
    rw [h1d, inv_pow] at hbig
    have hρT_pos : 0 < ρ ^ T := pow_pos hpos T
    have := (div_lt_iff₀ hε).mp hbig
    have hmul' : 1 < ε * (ρ ^ T)⁻¹ := by linarith
    have := mul_lt_mul_of_pos_right hmul' hρT_pos
    field_simp [ne_of_gt hρT_pos] at this
    linarith

/-! ### 2. The discrete-time persuasion game (print's exact move order, λ = 1) -/

/-- Information content of experiment `μ` at belief `p` (CKM Appendix A, eq. (3), λ = 1). -/
noncomputable def info (p : ℝ) (μ : FinDist) : ℝ :=
  if 0 < p ∧ p < 1 then μ.expect (fun q => |q - p| / (p * (1 - p))) else 0

lemma info_nonneg (p : ℝ) (μ : FinDist) : 0 ≤ info p μ := by
  dsimp [info]
  split_ifs with h
  · have hden : 0 < p * (1 - p) := mul_pos h.1 (by linarith)
    have h0 : μ.expect (fun _ => 0) = 0 := by simp [FinDist.expect_const]
    rw [← h0]
    exact μ.expect_mono _ _ (fun x _ => div_nonneg (abs_nonneg _) (le_of_lt hden))
  · exact le_rfl

/-- A feasible discrete-time experiment at belief `p` with period length `d > 0`. -/
structure Experiment (p d : ℝ) where
  dist : FinDist
  supp_mem : ∀ x ∈ dist.support, 0 ≤ x.2 ∧ x.2 ≤ 1
  martingale : dist.expect id = p
  budget : info p dist ≤ d

/-- Zero-information experiment (point mass at `p`). -/
def noInfoExp (p d : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 ≤ d) : Experiment p d where
  dist := {
    support := [(1, p)]
    prob_nonneg := by intro x hx; simp at hx; subst hx; norm_num
    prob_sum := by simp
  }
  supp_mem := by intro x hx; simp at hx; subst hx; exact ⟨hp0, hp1⟩
  martingale := by simp [FinDist.expect]
  budget := by
    dsimp [info]
    split_ifs
    · simp [FinDist.expect, hd]
    · exact hd

lemma info_noInfoExp (p d : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 ≤ d) :
    info p (noInfoExp p d hp0 hp1 hd).dist = 0 := by
  dsimp [info, noInfoExp, FinDist.expect]
  split_ifs <;> simp

/-- Baseline symmetric payoffs: `u_ℓ^L = 1, u_r^L = 0, u_r^R = 1, u_ℓ^R = 0, v = 1`. -/
def Uell (p : ℝ) : ℝ := 1 - p
def Ur (p : ℝ) : ℝ := p
noncomputable def pHat : ℝ := 1 / 2
noncomputable def p0 : ℝ := 3 / 4
noncomputable def qL : ℝ := 1 / 4
noncomputable def qR : ℝ := 7 / 8
noncomputable def pMin : ℝ := 1 / 4
noncomputable def pStar : ℝ := 39 / 40

/-- Public phases of the strategy profile (observable history summary). -/
inductive Phase
  | onPath
  | punish
  | N
  deriving DecidableEq

/-- Public state at the start of a period: phase and current belief `p ∈ [0, 1]`. -/
structure State where
  phase : Phase
  belief : ℝ
  bel_lo : 0 ≤ belief
  bel_hi : belief ≤ 1

/-- Receiver actions after observing the experiment `μ` AND its realized posterior `q`. -/
inductive ActionR
  | stopL
  | stopR
  | wait
  deriving DecidableEq

/-- Pure strategies (dependent on the exact observables of the print's move order). -/
def SenderStrat (d : ℝ) := (s : State) → Experiment s.belief d
def RecvStrat (d : ℝ) := (s : State) → Experiment s.belief d → ℝ → ActionR

/-- Phase transition when the Receiver chooses `wait` after observing `μ` and posterior `q`. -/
noncomputable def nextPhase (s : State) (μ : Experiment s.belief d) (q : ℝ) : Phase :=
  match s.phase with
  | Phase.N => Phase.N
  | Phase.onPath =>
      if s.belief = p0 then
        if μ.dist.support = [(3 / 16 * d, qL), (3 / 4 * d, qR), (1 - 15 / 16 * d, p0)]
        then if q = p0 then Phase.onPath else Phase.N
        else if pMin < q ∧ q < pStar then Phase.punish else Phase.N
      else Phase.N
  | Phase.punish =>
      if pMin < s.belief ∧ s.belief < pStar ∧ pMin < q ∧ q < pStar
      then Phase.punish else Phase.N

/-- Construct the next state cleanly (clamping `q` only for the type; on support `0 ≤ q ≤ 1`). -/
noncomputable def nextState {d : ℝ} (s : State) (μ : Experiment s.belief d) (q : ℝ) : State :=
  if hq : 0 ≤ q ∧ q ≤ 1 then ⟨nextPhase s μ q, q, hq.1, hq.2⟩ else ⟨Phase.N, 0, le_rfl, by norm_num⟩

/-- Exact finite-horizon Sender payoff (zero terminal payoff at horizon `T = 0`). -/
noncomputable def payoffS (d c : ℝ) : ℕ → SenderStrat d → RecvStrat d → State → ℝ
  | 0, _, _, _ => 0
  | T + 1, σ, τ, s =>
      let μ := σ s
      (-c * info s.belief μ.dist) +
      μ.dist.expect (fun q =>
        match τ s μ q with
        | ActionR.stopL => 0
        | ActionR.stopR => 1
        | ActionR.wait  => payoffS d c T σ τ (nextState s μ q))

/-- Exact finite-horizon Receiver payoff (zero terminal payoff at horizon `T = 0`). -/
noncomputable def payoffR (d c : ℝ) : ℕ → SenderStrat d → RecvStrat d → State → ℝ
  | 0, _, _, _ => 0
  | T + 1, σ, τ, s =>
      let μ := σ s
      (-c * info s.belief μ.dist) +
      μ.dist.expect (fun q =>
        match τ s μ q with
        | ActionR.stopL => Uell q
        | ActionR.stopR => Ur q
        | ActionR.wait  => payoffR d c T σ τ (nextState s μ q))

/-- Finite-horizon Sender payoff against `τ` when the Sender may condition on
    an arbitrary memory / history type `H` updated by `upd` at each period. -/
noncomputable def payoffS_hist {H : Type} (d c : ℝ)
    (upd : H → (s : State) → Experiment s.belief d → ℝ → H) :
    ℕ → (H → SenderStrat d) → RecvStrat d → State → H → ℝ
  | 0, _, _, _, _ => 0
  | T + 1, σ, τ, s, h =>
      let μ := σ h s
      (-c * info s.belief μ.dist) +
      μ.dist.expect (fun q =>
        match τ s μ q with
        | ActionR.stopL => 0
        | ActionR.stopR => 1
        | ActionR.wait  => payoffS_hist d c upd T σ τ (nextState s μ q) (upd h s μ q))

/-- Finite-horizon Receiver payoff against `σ` when the Receiver may condition on
    an arbitrary memory / history type `H` updated by `upd` at each period. -/
noncomputable def payoffR_hist {H : Type} (d c : ℝ)
    (upd : H → (s : State) → Experiment s.belief d → ℝ → H) :
    ℕ → SenderStrat d → (H → RecvStrat d) → State → H → ℝ
  | 0, _, _, _, _ => 0
  | T + 1, σ, τ, s, h =>
      let μ := σ s
      (-c * info s.belief μ.dist) +
      μ.dist.expect (fun q =>
        match τ h s μ q with
        | ActionR.stopL => Uell q
        | ActionR.stopR => Ur q
        | ActionR.wait  => payoffR_hist d c upd T σ τ (nextState s μ q) (upd h s μ q))

/-- Non-discounted equilibrium definition (limit over finite horizons, NO discounting):
    1. On the profile `(σ, τ)`, finite-horizon payoffs converge to `(V s, U s)` at every state `s`.
    2. For ANY memory / history type `H`, ANY update rule `upd`, ANY alternative
       history-dependent Sender strategy `σ' : H → SenderStrat d`, ANY state `s`,
       ANY memory `h : H`, and ANY horizon `T`, `payoffS_hist d c upd T σ' τ s h ≤ V s`.
    3. For ANY memory / history type `H`, ANY update rule `upd`, ANY alternative
       history-dependent Receiver strategy `τ' : H → RecvStrat d`, ANY state `s`,
       ANY memory `h : H`, and ANY horizon `T`, `payoffR_hist d c upd T σ τ' s h ≤ U s`. -/
def IsEquilibrium (d c : ℝ) (σ : SenderStrat d) (τ : RecvStrat d)
    (V U : State → ℝ) : Prop :=
  (∀ s ε, 0 < ε → ∃ T0 : ℕ, ∀ T, T0 ≤ T → |payoffS d c T σ τ s - V s| < ε) ∧
  (∀ s ε, 0 < ε → ∃ T0 : ℕ, ∀ T, T0 ≤ T → |payoffR d c T σ τ s - U s| < ε) ∧
  (∀ (H : Type) (upd : H → (s : State) → Experiment s.belief d → ℝ → H)
     (s : State) (h : H) (σ' : H → SenderStrat d) (T : ℕ),
     payoffS_hist d c upd T σ' τ s h ≤ V s) ∧
  (∀ (H : Type) (upd : H → (s : State) → Experiment s.belief d → ℝ → H)
     (s : State) (h : H) (τ' : H → RecvStrat d) (T : ℕ),
     payoffR_hist d c upd T σ τ' s h ≤ U s)

/-! ### 3. Phase N (Theorem 1 no-persuasion equilibrium) -/

/-- Experiment in Phase N at `0 < p < 1/2`: maximal weight allowed on `1/2`, remainder on `0` and `p`. -/
noncomputable def etaN (p d : ℝ) : ℝ :=
  min 1 (d * (1 - p) / (2 * (1 - 2 * p)))

lemma etaN_bounds {p d : ℝ} (hp1 : p < 1 / 2) (hd : 0 < d) :
    0 < etaN p d ∧ etaN p d ≤ 1 := by
  constructor
  · apply lt_min (by norm_num)
    exact div_pos (mul_pos hd (by linarith)) (by linarith)
  · exact min_le_left ..

noncomputable def muN (p d : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hd : 0 < d) : Experiment p d where
  dist := {
    support := [(etaN p d * (2 * p), 1 / 2), (etaN p d * (1 - 2 * p), 0), (1 - etaN p d, p)]
    prob_nonneg := by
      have ⟨hη0, hη1⟩ := etaN_bounds hp1 hd
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> nlinarith
    prob_sum := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
  }
  supp_mem := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> linarith
  martingale := by
    simp only [FinDist.expect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, id_eq]
    ring
  budget := by
    have ⟨hη0, _⟩ := etaN_bounds hp1 hd
    have hinfo_eq :
        info p {
          support := [(etaN p d * (2 * p), 1 / 2), (etaN p d * (1 - 2 * p), 0), (1 - etaN p d, p)]
          prob_nonneg := by
            have hη1 : etaN p d ≤ 1 := min_le_left ..
            intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> nlinarith
          prob_sum := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            ring
        } = 2 * etaN p d * (1 - 2 * p) / (1 - p) := by
      dsimp [info, FinDist.expect]
      rw [ite_eq_left ⟨hp0, by linarith⟩]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_self,
        abs_zero, zero_div, mul_zero, zero_sub, abs_neg]
      rw [abs_of_pos (by linarith : 0 < (1 / 2 : ℝ) - p), abs_of_pos hp0]
      field_simp [ne_of_gt hp0, ne_of_gt (show 0 < 1 - p by linarith)]; ring
    rw [hinfo_eq]
    have hle : etaN p d ≤ d * (1 - p) / (2 * (1 - 2 * p)) := min_le_right ..
    have hmul : etaN p d * (2 * (1 - 2 * p)) ≤ d * (1 - p) :=
      (le_div_iff₀ (by linarith : 0 < 2 * (1 - 2 * p))).mp hle
    rw [div_le_iff₀ (by linarith : 0 < 1 - p)]
    nlinarith

/-- Sender action in Phase N: pass if `p = 0`, `p ≥ 1/2`, or `p(1-p) ≤ c(1-2p)`; else `muN`. -/
noncomputable def senderN (d c : ℝ) (hd : 0 < d) (s : State) : Experiment s.belief d :=
  if h : 0 < s.belief ∧ s.belief < 1 / 2 ∧ c * (1 - 2 * s.belief) < s.belief * (1 - s.belief)
  then muN s.belief d h.1 h.2.1 hd
  else noInfoExp s.belief d s.bel_lo s.bel_hi (le_of_lt hd)

/-- Receiver action in Phase N: stop immediately, `r` iff `q ≥ 1/2`. -/
noncomputable def recvN (q : ℝ) : ActionR :=
  if pHat ≤ q then ActionR.stopR else ActionR.stopL

/-- Exact value functions in Phase N. -/
noncomputable def VN (d c p : ℝ) : ℝ :=
  if pHat ≤ p then 1
  else if 0 < p ∧ c * (1 - 2 * p) < p * (1 - p) then
    min (2 * p) (d * p * (1 - p) / (1 - 2 * p)) * (1 - c * (1 - 2 * p) / (p * (1 - p)))
  else 0

noncomputable def UN (d c p : ℝ) : ℝ :=
  if pHat ≤ p then p
  else if 0 < p ∧ c * (1 - 2 * p) < p * (1 - p) then
    1 - p - c * min (2 * (1 - 2 * p) / (1 - p)) d
  else 1 - p

lemma VN_nonneg {d c p : ℝ} (hd : 0 < d) : 0 ≤ VN d c p := by
  dsimp [VN]
  split_ifs with h1 h2
  · norm_num
  · have hpp : 0 < p * (1 - p) := mul_pos h2.1 (by simp [pHat] at h1; linarith)
    have h12 : 0 < 1 - 2 * p := by simp [pHat] at h1; linarith
    have hm : 0 ≤ min (2 * p) (d * p * (1 - p) / (1 - 2 * p)) :=
      le_min (by linarith) (div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hd) (le_of_lt h2.1)) (by simp [pHat] at h1; linarith)) (le_of_lt h12))
    have hf : 0 ≤ 1 - c * (1 - 2 * p) / (p * (1 - p)) := by
      have : c * (1 - 2 * p) / (p * (1 - p)) < 1 := (div_lt_one hpp).mpr h2.2
      linarith
    exact mul_nonneg hm hf
  · exact le_rfl

lemma UN_le_max {d c p : ℝ} (hd : 0 < d) (hc : 0 < c) : UN d c p ≤ max p (1 - p) := by
  dsimp [UN]
  split_ifs with h1 h2
  · exact le_max_left ..
  · have h1p : 0 < 1 - p := by simp [pHat] at h1; linarith
    have h12 : 0 < 1 - 2 * p := by simp [pHat] at h1; linarith
    have hm : 0 ≤ min (2 * (1 - 2 * p) / (1 - p)) d :=
      le_min (div_nonneg (by linarith) (le_of_lt h1p)) (le_of_lt hd)
    have hle : 1 - p - c * min (2 * (1 - 2 * p) / (1 - p)) d ≤ 1 - p := by
      linarith [mul_nonneg (le_of_lt hc) hm]
    exact hle.trans (le_max_right ..)
  · exact le_max_right ..

lemma UN_nonneg {d c p : ℝ} (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ UN d c p := by
  dsimp [UN]
  split_ifs with h1 h2
  · exact hp0
  · have h1p : 1 / 2 < 1 - p := by simp [pHat] at h1; linarith
    have hm : min (2 * (1 - 2 * p) / (1 - p)) d ≤ 2 * (1 - 2 * p) / (1 - p) := min_le_left ..
    have hk : 2 * (1 - 2 * p) / (1 - p) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  · linarith

/-- Exact Phase N Sender one-shot optimality: for ANY feasible experiment `μ` at `p`,
    `𝔼_μ[1_{q ≥ 1/2}] - c * I_p(μ) ≤ VN d c p`. -/
theorem phaseN_sender_optimal {d c p : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : Experiment p d) :
    -c * info p μ.dist + μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) ≤ VN d c p := by
  dsimp [VN]
  split_ifs with hph hact
  · -- p ≥ 1/2: indicator ≤ 1 and cost ≥ 0
    have h1 : μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) ≤ 1 := by
      calc μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0)
        _ ≤ μ.dist.expect (fun _ => 1) := μ.dist.expect_mono _ _ (fun _ _ => by split_ifs <;> norm_num)
        _ = 1 := μ.dist.expect_const 1
    linarith [mul_nonneg (le_of_lt hc) (info_nonneg p μ.dist)]
  · -- 0 < p < 1/2 and active: w := 𝔼[1_{q ≥ 1/2}] satisfies w ≤ 2p and I_p ≥ w(1-2p)/(p(1-p))
    push Not at hph
    have hp_pos : 0 < p := hact.1
    have hp_lt1 : p < 1 := by simp [pHat] at hph; linarith
    have h1p : 0 < 1 - p := by linarith
    have h12 : 0 < 1 - 2 * p := by simp [pHat] at hph; linarith
    have hpp : 0 < p * (1 - p) := mul_pos hp_pos h1p
    let w := μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0)
    -- Bound 1: w ≤ 2p by Markov (since (1/2) * 1_{q ≥ 1/2} ≤ q)
    have hw_le_2p : w ≤ 2 * p := by
      have hmarkov : μ.dist.expect (fun q => (1 / 2 : ℝ) * (if pHat ≤ q then (1 : ℝ) else 0)) ≤
          μ.dist.expect id :=
        μ.dist.expect_mono _ _ (fun x hx => by
          simp only [id_eq]
          split_ifs with h
          · simp [pHat] at h; linarith
          · linarith [(μ.supp_mem x hx).1])
      rw [μ.dist.expect_mul_left, μ.martingale] at hmarkov
      linarith
    -- Bound 2: w * (1 - 2p) / (p * (1 - p)) ≤ info p μ.dist
    have hinfo_lb : w * (1 - 2 * p) / (p * (1 - p)) ≤ info p μ.dist := by
      dsimp [info]
      rw [ite_eq_left ⟨hp_pos, hp_lt1⟩]
      have hpt : ∀ q, 0 ≤ q → q ≤ 1 →
          (1 - 2 * p) / (p * (1 - p)) * (if pHat ≤ q then (1 : ℝ) else 0) ≤
            |q - p| / (p * (1 - p)) + (1 / (p * (1 - p))) * (q - p) := by
        intro q _ _
        split_ifs with h
        · have hqp : 0 < q - p := by simp [pHat] at h hph; linarith
          rw [abs_of_pos hqp]
          simp [pHat] at h hph
          have : (1 - 2 * p) ≤ 2 * (q - p) := by linarith
          calc (1 - 2 * p) / (p * (1 - p)) * 1
            _ = (1 - 2 * p) / (p * (1 - p)) := by ring
            _ ≤ (2 * (q - p)) / (p * (1 - p)) := div_le_div_of_nonneg_right this (le_of_lt hpp)
            _ = (q - p) / (p * (1 - p)) + 1 / (p * (1 - p)) * (q - p) := by ring
        · push Not at h
          by_cases hqp : p ≤ q
          · rw [abs_of_nonneg (by linarith : 0 ≤ q - p)]
            simp only [mul_zero]
            have h0 : 0 ≤ (q - p) / (p * (1 - p)) := div_nonneg (by linarith) (le_of_lt hpp)
            have hrew : (q - p) / (p * (1 - p)) + 1 / (p * (1 - p)) * (q - p) = 2 * ((q - p) / (p * (1 - p))) := by ring
            linarith
          · push Not at hqp
            rw [abs_of_neg (by linarith : q - p < 0)]
            ring_nf; linarith
      have h1 : μ.dist.expect (fun q => (1 - 2 * p) / (p * (1 - p)) * (if pHat ≤ q then (1 : ℝ) else 0)) ≤
          μ.dist.expect (fun q => |q - p| / (p * (1 - p)) + 1 / (p * (1 - p)) * (q - p)) :=
        μ.dist.expect_mono _ _ (fun x hx => hpt x.2 (μ.supp_mem x hx).1 (μ.supp_mem x hx).2)
      rw [μ.dist.expect_mul_left, μ.dist.expect_add, μ.dist.expect_mul_left,
          μ.dist.expect_sub, μ.dist.expect_const, show μ.dist.expect (fun q => q) = p from μ.martingale] at h1
      have : w * (1 - 2 * p) / (p * (1 - p)) = (1 - 2 * p) / (p * (1 - p)) * w := by ring
      linarith
    have hw_le_info : w * (1 - 2 * p) / (p * (1 - p)) ≤ d := hinfo_lb.trans μ.budget
    have hw_le_d : w ≤ d * p * (1 - p) / (1 - 2 * p) := by
      have hmul : w * (1 - 2 * p) ≤ d * (p * (1 - p)) := (div_le_iff₀ hpp).mp hw_le_info
      rw [le_div_iff₀ h12]
      linarith
    have hw_le_min : w ≤ min (2 * p) (d * p * (1 - p) / (1 - 2 * p)) :=
      le_min hw_le_2p hw_le_d
    have hfac_nn : 0 ≤ 1 - c * (1 - 2 * p) / (p * (1 - p)) := by
      have : c * (1 - 2 * p) / (p * (1 - p)) < 1 := (div_lt_one hpp).mpr hact.2
      linarith
    have hcost_ge : c * (w * (1 - 2 * p) / (p * (1 - p))) ≤ c * info p μ.dist :=
      mul_le_mul_of_nonneg_left hinfo_lb (le_of_lt hc)
    have hrew : -c * (w * (1 - 2 * p) / (p * (1 - p))) + w =
        w * (1 - c * (1 - 2 * p) / (p * (1 - p))) := by ring
    linarith [mul_le_mul_of_nonneg_right hw_le_min hfac_nn]
  · -- p = 0 or inactive (c*(1-2p) ≥ p*(1-p))
    push Not at hph
    by_cases hpz : p = 0
    · subst hpz
      have h0 : μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) = 0 := by
        have hle : μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) ≤
            μ.dist.expect (fun q => 2 * q) :=
          μ.dist.expect_mono _ _ (fun x hx => by
            split_ifs with h
            · simp [pHat] at h; linarith
            · linarith [(μ.supp_mem x hx).1])
        rw [μ.dist.expect_mul_left, show μ.dist.expect (fun q => q) = 0 from μ.martingale] at hle
        have hge : 0 ≤ μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) := by
          calc (0 : ℝ) = μ.dist.expect (fun _ => 0) := (μ.dist.expect_const 0).symm
            _ ≤ μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) :=
              μ.dist.expect_mono _ _ (fun _ _ => by split_ifs <;> norm_num)
        linarith
      rw [h0]
      linarith [mul_nonneg (le_of_lt hc) (info_nonneg 0 μ.dist)]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
      have hp_lt1 : p < 1 := by simp [pHat] at hph; linarith
      have h12 : 0 < 1 - 2 * p := by simp [pHat] at hph; linarith
      have hpp : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
      have hc_ge : p * (1 - p) ≤ c * (1 - 2 * p) := by
        by_contra hlt; push Not at hlt; exact hact ⟨hp_pos, hlt⟩
      let w := μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0)
      have hinfo_lb : w * (1 - 2 * p) / (p * (1 - p)) ≤ info p μ.dist := by
        dsimp [info]; rw [ite_eq_left ⟨hp_pos, hp_lt1⟩]
        have hpt : ∀ q, 0 ≤ q → q ≤ 1 →
            (1 - 2 * p) / (p * (1 - p)) * (if pHat ≤ q then (1 : ℝ) else 0) ≤
              |q - p| / (p * (1 - p)) + (1 / (p * (1 - p))) * (q - p) := by
          intro q _ _
          split_ifs with h
          · rw [abs_of_pos (by simp [pHat] at h hph; linarith : 0 < q - p)]
            simp [pHat] at h hph
            calc (1 - 2 * p) / (p * (1 - p)) * 1
              _ = (1 - 2 * p) / (p * (1 - p)) := by ring
              _ ≤ (2 * (q - p)) / (p * (1 - p)) := div_le_div_of_nonneg_right (by linarith) (le_of_lt hpp)
              _ = (q - p) / (p * (1 - p)) + 1 / (p * (1 - p)) * (q - p) := by ring
          · push Not at h
            by_cases hqp : p ≤ q
            · rw [abs_of_nonneg (by linarith : 0 ≤ q - p)]
              simp only [mul_zero]
              have h0 : 0 ≤ (q - p) / (p * (1 - p)) := div_nonneg (by linarith) (le_of_lt hpp)
              have hrew : (q - p) / (p * (1 - p)) + 1 / (p * (1 - p)) * (q - p) = 2 * ((q - p) / (p * (1 - p))) := by ring
              linarith
            · push Not at hqp
              rw [abs_of_neg (by linarith : q - p < 0)]; ring_nf; linarith
        have h1 : μ.dist.expect (fun q => (1 - 2 * p) / (p * (1 - p)) * (if pHat ≤ q then (1 : ℝ) else 0)) ≤
            μ.dist.expect (fun q => |q - p| / (p * (1 - p)) + 1 / (p * (1 - p)) * (q - p)) :=
          μ.dist.expect_mono _ _ (fun x hx => hpt x.2 (μ.supp_mem x hx).1 (μ.supp_mem x hx).2)
        rw [μ.dist.expect_mul_left, μ.dist.expect_add, μ.dist.expect_mul_left,
            μ.dist.expect_sub, μ.dist.expect_const, show μ.dist.expect (fun q => q) = p from μ.martingale] at h1
        have : w * (1 - 2 * p) / (p * (1 - p)) = (1 - 2 * p) / (p * (1 - p)) * w := by ring
        linarith
      have hcost_ge : w ≤ c * info p μ.dist := by
        have h1 : w ≤ c * (w * (1 - 2 * p) / (p * (1 - p))) := by
          have hw_nn : 0 ≤ w := by
            rw [← μ.dist.expect_const 0]
            exact μ.dist.expect_mono _ _ (fun _ _ => by split_ifs <;> norm_num)
          have hfac : 1 ≤ c * (1 - 2 * p) / (p * (1 - p)) := (one_le_div hpp).mpr hc_ge
          have hrew : c * (w * (1 - 2 * p) / (p * (1 - p))) = w * (c * (1 - 2 * p) / (p * (1 - p))) := by ring
          rw [hrew]; nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left hinfo_lb (le_of_lt hc))
      linarith

/-- Exact Phase N Bellman equations (attained with equality by `senderN`). -/
theorem bellman_phaseN {d c : ℝ} (hd : 0 < d) (s : State) :
    let μ := senderN d c hd s;
    -c * info s.belief μ.dist + μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) =
        VN d c s.belief ∧
    -c * info s.belief μ.dist + μ.dist.expect (fun q => if pHat ≤ q then Ur q else Uell q) =
        UN d c s.belief := by
  dsimp [senderN, VN, UN]
  by_cases hact : 0 < s.belief ∧ s.belief < 1 / 2 ∧ c * (1 - 2 * s.belief) < s.belief * (1 - s.belief)
  · rw [dif_pos hact]
    have hnotph : ¬ pHat ≤ s.belief := by simp [pHat]; linarith [hact.2.1]
    rw [if_neg hnotph, if_pos ⟨hact.1, hact.2.2⟩, if_neg hnotph, if_pos ⟨hact.1, hact.2.2⟩]
    have hp0 := hact.1
    have hp1 : s.belief < 1 / 2 := hact.2.1
    have h1p : 0 < 1 - s.belief := by linarith
    have h12 : 0 < 1 - 2 * s.belief := by linarith
    have hpp : 0 < s.belief * (1 - s.belief) := mul_pos hp0 h1p
    have hinfo : info s.belief (muN s.belief d hp0 hp1 hd).dist =
        2 * etaN s.belief d * (1 - 2 * s.belief) / (1 - s.belief) := by
      dsimp [info, muN, FinDist.expect]
      rw [ite_eq_left ⟨hp0, by linarith⟩]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_self,
        abs_zero, zero_div, mul_zero, zero_sub, abs_neg]
      rw [abs_of_pos (by linarith : 0 < (1 / 2 : ℝ) - s.belief), abs_of_pos hp0]
      field_simp [ne_of_gt hp0, ne_of_gt h1p]; ring
    have hη_scale :
        etaN s.belief d * (2 * s.belief) =
          min (2 * s.belief) (d * s.belief * (1 - s.belief) / (1 - 2 * s.belief)) := by
      dsimp [etaN]
      rw [min_mul_of_nonneg _ _ (by linarith : 0 ≤ 2 * s.belief)]
      have h1 : d * (1 - s.belief) / (2 * (1 - 2 * s.belief)) * (2 * s.belief) =
          d * s.belief * (1 - s.belief) / (1 - 2 * s.belief) := by
        field_simp [ne_of_gt h12]
      exact congrArg₂ min (one_mul _) h1
    have hη_info :
        2 * etaN s.belief d * (1 - 2 * s.belief) / (1 - s.belief) =
          min (2 * (1 - 2 * s.belief) / (1 - s.belief)) d := by
      dsimp [etaN]
      have h1 : 0 ≤ 2 * (1 - 2 * s.belief) / (1 - s.belief) := div_nonneg (by linarith) (le_of_lt h1p)
      calc
        2 * min 1 (d * (1 - s.belief) / (2 * (1 - 2 * s.belief))) * (1 - 2 * s.belief) / (1 - s.belief)
          = min 1 (d * (1 - s.belief) / (2 * (1 - 2 * s.belief))) * (2 * (1 - 2 * s.belief) / (1 - s.belief)) := by ring
        _ = min (1 * (2 * (1 - 2 * s.belief) / (1 - s.belief)))
                ((d * (1 - s.belief) / (2 * (1 - 2 * s.belief))) * (2 * (1 - 2 * s.belief) / (1 - s.belief))) :=
              min_mul_of_nonneg _ _ h1
        _ = min (2 * (1 - 2 * s.belief) / (1 - s.belief)) d := by
              have h2 : d * (1 - s.belief) / (2 * (1 - 2 * s.belief)) *
                  (2 * (1 - 2 * s.belief) / (1 - s.belief)) = d := by
                field_simp [ne_of_gt h12, ne_of_gt h1p]
                exact div_self (by linarith)
              exact congrArg₂ min (one_mul _) h2
    constructor
    · rw [hinfo]
      dsimp [muN, FinDist.expect]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [ite_eq_left (by simp [pHat]), ite_eq_right (by simp [pHat]),
          ite_eq_right (by simp [pHat]; linarith)]
      rw [← hη_scale]
      field_simp [ne_of_gt h1p, ne_of_gt hp0]; ring
    · rw [hinfo]
      dsimp [muN, FinDist.expect]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [ite_eq_left (by simp [pHat]), ite_eq_right (by simp [pHat]),
          ite_eq_right (by simp [pHat]; linarith)]
      dsimp [Ur, Uell]
      rw [← hη_info]
      ring
  · rw [dif_neg hact]
    have hinfo0 := info_noInfoExp s.belief d s.bel_lo s.bel_hi (le_of_lt hd)
    rw [hinfo0]
    by_cases hph : pHat ≤ s.belief
    · rw [if_pos hph, if_pos hph]
      simp [noInfoExp, FinDist.expect, hph, Ur]
    · have hnot : ¬ (0 < s.belief ∧ c * (1 - 2 * s.belief) < s.belief * (1 - s.belief)) := by
        intro h; exact hact ⟨h.1, by simp [pHat] at hph; linarith, h.2⟩
      rw [if_neg hph, if_neg hnot, if_neg hph, if_neg hnot]
      simp [noInfoExp, FinDist.expect, hph, Uell]

/-! ### 4. Phase punish with interior target p* = 39/40 < 1 -/

noncomputable def Kpun (q : ℝ) : ℝ :=
  if pMin < q ∧ q < pStar then 2 * (pStar - q) / (pStar * (1 - q)) else 0

noncomputable def Vpun (c q : ℝ) : ℝ :=
  if q ≤ pMin then 0
  else if pStar ≤ q then 1
  else q / pStar - c * Kpun q

noncomputable def Upun (c q : ℝ) : ℝ :=
  if q ≤ pMin then 1 - q
  else if pStar ≤ q then q
  else 1 - q * (1 - pStar) / pStar - c * Kpun q

noncomputable def etaPun (p d : ℝ) : ℝ :=
  min 1 (d * pStar * (1 - p) / (2 * (pStar - p)))

lemma etaPun_bounds {p d : ℝ} (hp1 : p < 1) (hpS : p < pStar) (hd : 0 < d) :
    0 < etaPun p d ∧ etaPun p d ≤ 1 := by
  constructor
  · apply lt_min (by norm_num)
    exact div_pos (mul_pos (mul_pos hd (by simp [pStar])) (by linarith)) (by linarith)
  · exact min_le_left ..

noncomputable def muPun (p d : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hpS : p < pStar) (hd : 0 < d) :
    Experiment p d where
  dist := {
    support :=
      [ (etaPun p d * ((pStar - p) / pStar), 0),
        (etaPun p d * (p / pStar), pStar),
        (1 - etaPun p d, p) ]
    prob_nonneg := by
      have ⟨hη0, hη1⟩ := etaPun_bounds hp1 hpS hd
      have hpS0 : 0 < pStar := by simp [pStar]
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact mul_nonneg (le_of_lt hη0) (div_nonneg (by linarith) (le_of_lt hpS0))
      · exact mul_nonneg (le_of_lt hη0) (div_nonneg (le_of_lt hp0) (le_of_lt hpS0))
      · linarith
    prob_sum := by
      have hpSne : pStar ≠ 0 := by simp [pStar]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      field_simp [hpSne]; ring
  }
  supp_mem := by
    have hpSne : pStar ≤ 1 := by simp [pStar]; norm_num
    have hpS0 : 0 ≤ pStar := by simp [pStar]; norm_num
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨hpS0, hpSne⟩
    · exact ⟨le_of_lt hp0, le_of_lt hp1⟩
  martingale := by
    have hpSne : pStar ≠ 0 := by simp [pStar]
    simp only [FinDist.expect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, id_eq]
    field_simp [hpSne]; ring
  budget := by
    have ⟨hη0, _⟩ := etaPun_bounds hp1 hpS hd
    have hpSne : pStar ≠ 0 := by simp [pStar]
    have h1p : 1 - p ≠ 0 := by linarith
    have hpne : p ≠ 0 := ne_of_gt hp0
    have hinfo_eq :
        info p {
          support :=
            [ (etaPun p d * ((pStar - p) / pStar), 0),
              (etaPun p d * (p / pStar), pStar),
              (1 - etaPun p d, p) ]
          prob_nonneg := by
            have hη1 : etaPun p d ≤ 1 := min_le_left ..
            intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact mul_nonneg (le_of_lt hη0) (div_nonneg (by linarith) (by simp [pStar]; norm_num))
            · exact mul_nonneg (le_of_lt hη0) (div_nonneg (le_of_lt hp0) (by simp [pStar]; norm_num))
            · linarith
          prob_sum := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            field_simp [hpSne]; ring
        } = 2 * etaPun p d * (pStar - p) / (pStar * (1 - p)) := by
      dsimp [info, FinDist.expect]
      rw [ite_eq_left ⟨hp0, hp1⟩]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_self,
        abs_zero, zero_div, mul_zero, zero_sub, abs_neg]
      rw [abs_of_pos hp0, abs_of_pos (sub_pos.mpr hpS)]
      field_simp [hpSne, h1p, hpne]; ring
    rw [hinfo_eq]
    have hle : etaPun p d ≤ d * pStar * (1 - p) / (2 * (pStar - p)) := min_le_right ..
    have hmul : etaPun p d * (2 * (pStar - p)) ≤ d * pStar * (1 - p) :=
      (le_div_iff₀ (by linarith : 0 < 2 * (pStar - p))).mp hle
    rw [div_le_iff₀ (mul_pos (by simp [pStar]) (by linarith))]
    linarith

lemma Vpun_nonneg {c q : ℝ} (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000) : 0 ≤ Vpun c q := by
  dsimp [Vpun]
  split_ifs with h1 h2
  · exact le_rfl
  · norm_num
  · push Not at h1 h2
    simp only [Kpun, h1, h2, and_self, ite_true]
    have hK_le : 2 * (pStar - q) / (pStar * (1 - q)) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos (by simp [pStar]) (by simp [pStar] at h2; linarith))]
      have hq0 : 0 ≤ q := by simp [pMin] at h1; linarith
      simp [pStar] at h2 ⊢; linarith
    have hcK : c * (2 * (pStar - q) / (pStar * (1 - q))) ≤ 2 * c := by nlinarith
    have hq_lo : (1 / 4 : ℝ) < q := by simpa [pMin] using h1
    have hq_hi : q < 39 / 40 := by simpa [pStar] using h2
    have hq_div : q / pStar = 40 / 39 * q := by simp [pStar]; ring
    rw [hq_div]; linarith

lemma Upun_ge_max {c q : ℝ} (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000)
    (hqM : pMin < q) (hqS : q < pStar) :
    max q (1 - q) ≤ Upun c q := by
  have hUq : Upun c q = 1 - q * (1 - pStar) / pStar - c * (2 * (pStar - q) / (pStar * (1 - q))) := by
    simp [Upun, not_le.mpr hqM, not_le.mpr hqS, Kpun, hqM, hqS]
  have hpS0 : 0 < pStar := by simp [pStar]
  have h1q : 1 / 40 < 1 - q := by simp [pStar] at hqS; linarith
  apply max_le
  · rw [hUq]
    have hfac :
        1 - q * (1 - pStar) / pStar - c * (2 * (pStar - q) / (pStar * (1 - q))) - q =
          (pStar - q) * (1 - q - 2 * c) / (pStar * (1 - q)) := by
      field_simp [ne_of_gt hpS0, ne_of_gt (show 0 < 1 - q by linarith)]; ring
    have hnn : 0 ≤ (pStar - q) * (1 - q - 2 * c) / (pStar * (1 - q)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt (mul_pos hpS0 (by linarith)))
    linarith
  · rw [hUq]
    have hK_le : 2 * (pStar - q) / (pStar * (1 - q)) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hpS0 (by linarith))]
      have hq0 : 0 ≤ q := by simp [pMin] at hqM; linarith
      simp [pStar] at hqS ⊢; linarith
    have hcK : c * (2 * (pStar - q) / (pStar * (1 - q))) ≤ 2 * c := by nlinarith
    have hlin : q * (1 - pStar) / pStar = q / 39 := by simp [pStar]; ring
    rw [hlin]
    have hqM' : (1 / 4 : ℝ) < q := by simpa [pMin] using hqM
    have hqS' : q < 39 / 40 := by simpa [pStar] using hqS
    linarith

lemma Upun_nonneg {c q : ℝ} (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ Upun c q := by
  by_cases h1 : q ≤ pMin
  · simp [Upun, h1]; linarith
  · by_cases h2 : pStar ≤ q
    · simp [Upun, h1, h2]; exact hq0
    · push Not at h1 h2
      have := Upun_ge_max hc0 hc_hi h1 h2
      linarith [le_max_left q (1 - q)]

theorem bellman_punish {p d c : ℝ} (hpM : pMin < p) (hpS : p < pStar) (hd : 0 < d) :
    let μ := (muPun p d (by simp [pMin] at hpM; linarith) (by simp [pStar] at hpS; linarith) hpS hd).dist;
    -c * info p μ + μ.expect (Vpun c) = Vpun c p ∧
    -c * info p μ + μ.expect (Upun c) = Upun c p := by
  have hp0 : 0 < p := by simp [pMin] at hpM; linarith
  have hp1 : p < 1 := by simp [pStar] at hpS; linarith
  have hpSne : pStar ≠ 0 := by simp [pStar]
  have h1p : 1 - p ≠ 0 := by linarith
  have hpne : p ≠ 0 := ne_of_gt hp0
  have h0M : (0 : ℝ) ≤ pMin := by simp [pMin]
  have hnotSM : ¬ pStar ≤ pMin := by simp [pStar, pMin]; norm_num
  have hV0 : Vpun c 0 = 0 := by simp [Vpun, h0M]
  have hVS : Vpun c pStar = 1 := by simp [Vpun, hnotSM]
  have hU0 : Upun c 0 = 1 := by simp [Upun, h0M]
  have hUS : Upun c pStar = pStar := by simp [Upun, hnotSM]
  have hKp : Kpun p = 2 * (pStar - p) / (pStar * (1 - p)) := by simp [Kpun, hpM, hpS]
  have hVp : Vpun c p = p / pStar - c * Kpun p := by simp [Vpun, not_le.mpr hpM, not_le.mpr hpS]
  have hUp : Upun c p = 1 - p * (1 - pStar) / pStar - c * Kpun p := by
    simp [Upun, not_le.mpr hpM, not_le.mpr hpS]
  have hinfo : info p (muPun p d hp0 hp1 hpS hd).dist = 2 * etaPun p d * (pStar - p) / (pStar * (1 - p)) := by
    dsimp [info, muPun, FinDist.expect]
    rw [ite_eq_left ⟨hp0, hp1⟩]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_self,
      abs_zero, zero_div, mul_zero, zero_sub, abs_neg]
    rw [abs_of_pos hp0, abs_of_pos (sub_pos.mpr hpS)]
    field_simp [hpSne, h1p, hpne]; ring
  constructor
  · rw [hinfo, hVp, hKp]
    dsimp [muPun, FinDist.expect]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hV0, hVS, hVp, hKp]
    field_simp [hpSne, h1p]; ring
  · rw [hinfo, hUp, hKp]
    dsimp [muPun, FinDist.expect]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hU0, hUS, hUp, hKp]
    field_simp [hpSne, h1p]; ring

noncomputable def betaS (c p : ℝ) : ℝ :=
  1 / pStar + c * (2 * p - pStar) / (pStar * p * (1 - p))

lemma punish_sender_supporting_line {c p q : ℝ}
    (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000) (hpM : pMin < p) (hpS : p < pStar)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Vpun c q - Vpun c p - c * (|q - p| / (p * (1 - p))) ≤ betaS c p * (q - p) := by
  have hp0 : 0 < p := by simp [pMin] at hpM; linarith
  have hp1 : p < 1 := by simp [pStar] at hpS; linarith
  have hpS0 : 0 < pStar := by simp [pStar]
  have hpS1 : pStar < 1 := by simp [pStar]; norm_num
  have hden_p : 0 < pStar * p * (1 - p) := mul_pos (mul_pos hpS0 hp0) (by linarith)
  have hKp : Kpun p = 2 * (pStar - p) / (pStar * (1 - p)) := by simp [Kpun, hpM, hpS]
  have hVp : Vpun c p = p / pStar - c * Kpun p := by
    simp [Vpun, not_le.mpr hpM, not_le.mpr hpS]
  rw [hVp, hKp]
  by_cases hqM : q ≤ pMin
  · have hVq : Vpun c q = 0 := by simp [Vpun, hqM]
    rw [hVq, abs_of_neg (by linarith : q - p < 0)]
    have hdiff :
        betaS c p * (q - p) -
          (0 - (p / pStar - c * (2 * (pStar - p) / (pStar * (1 - p)))) -
            c * (-(q - p) / (p * (1 - p)))) =
          q * (1 / pStar + 2 * c * (p - pStar) / (pStar * p * (1 - p))) := by
      dsimp [betaS]; field_simp [ne_of_gt hpS0, ne_of_gt hp0, ne_of_gt (sub_pos.mpr hp1)]; ring
    have hfac_pos : 0 < 1 / pStar + 2 * c * (p - pStar) / (pStar * p * (1 - p)) := by
      have hnum : 0 < p * (1 - p) + 2 * c * (p - pStar) := by
        simp [pMin, pStar] at hpM hpS; nlinarith
      have hrew : 1 / pStar + 2 * c * (p - pStar) / (pStar * p * (1 - p)) =
          (p * (1 - p) + 2 * c * (p - pStar)) / (pStar * p * (1 - p)) := by
        field_simp [ne_of_gt hpS0, ne_of_gt hp0, ne_of_gt (sub_pos.mpr hp1)]
      rw [hrew]; exact div_pos hnum hden_p
    linarith [mul_nonneg hq0 (le_of_lt hfac_pos)]
  · push Not at hqM
    by_cases hqS : pStar ≤ q
    · have hVq : Vpun c q = 1 := by simp [Vpun, not_le.mpr hqM, hqS]
      rw [hVq, abs_of_pos (by linarith : 0 < q - p)]
      have hdiff :
          betaS c p * (q - p) -
            (1 - (p / pStar - c * (2 * (pStar - p) / (pStar * (1 - p)))) -
              c * ((q - p) / (p * (1 - p)))) =
            (q - pStar) * (1 / pStar + 2 * c / (pStar * (1 - p))) := by
        dsimp [betaS]; field_simp [ne_of_gt hpS0, ne_of_gt hp0, ne_of_gt (sub_pos.mpr hp1)]; ring
      have hfac_pos : 0 < 1 / pStar + 2 * c / (pStar * (1 - p)) :=
        add_pos (div_pos one_pos hpS0) (div_pos (by linarith) (mul_pos hpS0 (by linarith)))
      linarith [mul_nonneg (sub_nonneg.mpr hqS) (le_of_lt hfac_pos)]
    · push Not at hqS
      have hKq : Kpun q = 2 * (pStar - q) / (pStar * (1 - q)) := by simp [Kpun, hqM, hqS]
      have hVq : Vpun c q = q / pStar - c * Kpun q := by
        simp [Vpun, not_le.mpr hqM, not_le.mpr hqS]
      have h1q : 0 < 1 - q := by linarith
      rw [hVq, hKq]
      by_cases hqp : q ≤ p
      · rw [abs_of_nonpos (by linarith : q - p ≤ 0)]
        have hdiff :
            betaS c p * (q - p) -
              ((q / pStar - c * (2 * (pStar - q) / (pStar * (1 - q)))) -
                (p / pStar - c * (2 * (pStar - p) / (pStar * (1 - p)))) -
                c * (-(q - p) / (p * (1 - p)))) =
              2 * c * (p - q) * ((pStar - p) * (1 - q) + p * (1 - pStar)) /
                (pStar * p * (1 - p) * (1 - q)) := by
          dsimp [betaS]
          field_simp [ne_of_gt hpS0, ne_of_gt hp0, ne_of_gt (sub_pos.mpr hp1), ne_of_gt h1q]
          ring
        have hpos : 0 ≤ 2 * c * (p - q) * ((pStar - p) * (1 - q) + p * (1 - pStar)) /
            (pStar * p * (1 - p) * (1 - q)) := by
          apply div_nonneg
          · exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
              (add_nonneg (mul_nonneg (by linarith) (le_of_lt h1q))
                          (mul_nonneg (le_of_lt hp0) (by linarith)))
          · exact le_of_lt (mul_pos hden_p h1q)
        linarith
      · push Not at hqp
        rw [abs_of_pos (by linarith : 0 < q - p)]
        have hdiff :
            betaS c p * (q - p) -
              ((q / pStar - c * (2 * (pStar - q) / (pStar * (1 - q)))) -
                (p / pStar - c * (2 * (pStar - p) / (pStar * (1 - p)))) -
                c * ((q - p) / (p * (1 - p)))) =
              2 * c * (q - p) * (pStar - q) / (pStar * (1 - p) * (1 - q)) := by
          dsimp [betaS]
          field_simp [ne_of_gt hpS0, ne_of_gt hp0, ne_of_gt (sub_pos.mpr hp1), ne_of_gt h1q]
          ring
        have hpos : 0 ≤ 2 * c * (q - p) * (pStar - q) / (pStar * (1 - p) * (1 - q)) :=
          div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
                     (le_of_lt (mul_pos (mul_pos hpS0 (by linarith)) h1q))
        linarith

theorem punish_sender_optimal {p d c : ℝ} (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000)
    (hpM : pMin < p) (hpS : p < pStar) (μ : Experiment p d) :
    -c * info p μ.dist + μ.dist.expect (Vpun c) ≤ Vpun c p := by
  have hp0 : 0 < p := by simp [pMin] at hpM; linarith
  have hp1 : p < 1 := by simp [pStar] at hpS; linarith
  dsimp [info]
  rw [ite_eq_left ⟨hp0, hp1⟩]
  have := expect_le_of_supporting_line μ.dist p c (betaS c p) (Vpun c)
    μ.supp_mem μ.martingale
    (fun q hq0 hq1 => punish_sender_supporting_line hc0 hc_hi hpM hpS hq0 hq1)
  linarith

/-! ### 5. Complete 4-phase strategy profile (σ*, τ*) -/

noncomputable def muOn (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1) : Experiment p0 d where
  dist := {
    support := [(3 / 16 * d, qL), (3 / 4 * d, qR), (1 - 15 / 16 * d, p0)]
    prob_nonneg := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> linarith
    prob_sum := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
  }
  supp_mem := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [qL, qR, p0] <;> norm_num
  martingale := by
    simp only [FinDist.expect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, id_eq, qL, qR, p0]
    ring
  budget := by
    dsimp [info, FinDist.expect]
    rw [ite_eq_left ⟨by simp [p0], by simp [p0]; norm_num⟩]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, qL, qR, p0]
    norm_num; linarith

noncomputable def Von (c : ℝ) : ℝ := 4 / 5 - 16 / 15 * c
noncomputable def Uon (c : ℝ) : ℝ := 17 / 20 - 16 / 15 * c

/-- The Sender's equilibrium strategy `σ*`. -/
noncomputable def sigmaStar (d c : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1) : SenderStrat d :=
  fun s =>
    match s.phase with
    | Phase.N => senderN d c hd0 s
    | Phase.onPath =>
        if h : s.belief = p0 then h ▸ muOn d hd0 hd1
        else senderN d c hd0 s
    | Phase.punish =>
        if h : pMin < s.belief ∧ s.belief < pStar then
          muPun s.belief d (by simp [pMin] at h; linarith) (by simp [pStar] at h; linarith) h.2 hd0
        else senderN d c hd0 s

/-- The Receiver's equilibrium strategy `τ*` (print's exact move order: sees `s`, `μ`, and `q`). -/
noncomputable def tauStar (d : ℝ) : RecvStrat d :=
  fun s μ q =>
    match s.phase with
    | Phase.N => recvN q
    | Phase.onPath =>
        if s.belief = p0 then
          if μ.dist.support = [(3 / 16 * d, qL), (3 / 4 * d, qR), (1 - 15 / 16 * d, p0)]
          then if q = qL then ActionR.stopL else if q = qR then ActionR.stopR else ActionR.wait
          else if q ≤ pMin then ActionR.stopL
          else if pStar ≤ q then ActionR.stopR
          else ActionR.wait
        else recvN q
    | Phase.punish =>
        if pMin < s.belief ∧ s.belief < pStar then
          if q ≤ pMin then ActionR.stopL
          else if pStar ≤ q then ActionR.stopR
          else ActionR.wait
        else recvN q

/-- Equilibrium value functions across all states. -/
noncomputable def Vstar (d c : ℝ) (s : State) : ℝ :=
  match s.phase with
  | Phase.N => VN d c s.belief
  | Phase.onPath => if s.belief = p0 then Von c else VN d c s.belief
  | Phase.punish => if pMin < s.belief ∧ s.belief < pStar then Vpun c s.belief else VN d c s.belief

noncomputable def Ustar (d c : ℝ) (s : State) : ℝ :=
  match s.phase with
  | Phase.N => UN d c s.belief
  | Phase.onPath => if s.belief = p0 then Uon c else UN d c s.belief
  | Phase.punish => if pMin < s.belief ∧ s.belief < pStar then Upun c s.belief else UN d c s.belief

/-! ### 6. One-shot deviation optimality implies finite-horizon upper bound -/

lemma Vstar_nonneg {d c : ℝ} (hd : 0 < d) (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000) (s : State) :
    0 ≤ Vstar d c s := by
  cases s with
  | mk ph bel bl bh =>
    cases ph <;> dsimp [Vstar]
    · split_ifs
      · dsimp [Von]; linarith
      · exact VN_nonneg hd
    · split_ifs
      · exact Vpun_nonneg hc0 hc_hi
      · exact VN_nonneg hd
    · exact VN_nonneg hd

lemma Ustar_nonneg {d c : ℝ} (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000) (s : State) :
    0 ≤ Ustar d c s := by
  cases s with
  | mk ph bel bl bh =>
    cases ph <;> dsimp [Ustar]
    · split_ifs
      · dsimp [Uon]; linarith
      · exact UN_nonneg hc0 hc_hi bl bh
    · split_ifs
      · exact Upun_nonneg hc0 hc_hi bl bh
      · exact UN_nonneg hc0 hc_hi bl bh
    · exact UN_nonneg hc0 hc_hi bl bh

/-- **No Sender strategy beats `Vstar` at ANY horizon `T` from ANY state `s`.** -/
lemma info_muOn_eq {p d : ℝ} (hp : p = p0) (μ : Experiment p d)
    (hμ : μ.dist.support = [(3 / 16 * d, qL), (3 / 4 * d, qR), (1 - 15 / 16 * d, p0)]) :
    info p μ.dist = d := by
  subst hp
  dsimp [info, FinDist.expect]
  rw [hμ, ite_eq_left ⟨by simp [p0], by simp [p0]; norm_num⟩]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, qL, qR, p0]
  norm_num; linarith

lemma VN_le_one {d c p : ℝ} (hd : 0 < d) (hc0 : 0 < c) : VN d c p ≤ 1 := by
  dsimp [VN]
  split_ifs with h1 h2
  · exact le_rfl
  · have hm : min (2 * p) (d * p * (1 - p) / (1 - 2 * p)) ≤ 1 :=
      (min_le_left ..).trans (by simp [pHat] at h1; linarith)
    have hnn_m : 0 ≤ min (2 * p) (d * p * (1 - p) / (1 - 2 * p)) :=
      le_min (by linarith [h2.1])
        (div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hd) (le_of_lt h2.1))
          (by simp [pHat] at h1; linarith : 0 ≤ 1 - p)) (by simp [pHat] at h1; linarith : 0 ≤ 1 - 2 * p))
    have hf : 1 - c * (1 - 2 * p) / (p * (1 - p)) ≤ 1 := by
      have : 0 ≤ c * (1 - 2 * p) / (p * (1 - p)) :=
        div_nonneg (mul_nonneg (le_of_lt hc0) (by simp [pHat] at h1; linarith : 0 ≤ 1 - 2 * p))
                   (le_of_lt (mul_pos h2.1 (by simp [pHat] at h1; linarith)))
      linarith
    have := mul_le_mul_of_nonneg_left hf hnn_m
    linarith
  · norm_num

lemma Vstar_le_one {d c : ℝ} (hd : 0 < d) (hc0 : 0 < c) (s : State) : Vstar d c s ≤ 1 := by
  cases s with
  | mk ph bel bl bh =>
    cases ph <;> dsimp [Vstar]
    · split_ifs
      · dsimp [Von]; linarith
      · exact VN_le_one hd hc0
    · split_ifs with hmid
      · dsimp [Vpun]
        rw [ite_eq_right (not_le.mpr hmid.1), ite_eq_right (not_le.mpr hmid.2)]
        dsimp [Kpun]
        rw [ite_eq_left hmid]
        have hK_nn : 0 ≤ 2 * (pStar - bel) / (pStar * (1 - bel)) :=
          div_nonneg (by linarith [hmid.2])
            (le_of_lt (mul_pos (by simp [pStar]) (by simp [pStar] at hmid; linarith)))
        have : bel / pStar ≤ 1 := (div_le_one (by simp [pStar])).mpr (le_of_lt hmid.2)
        nlinarith
      · exact VN_le_one hd hc0
    · exact VN_le_one hd hc0

lemma Ustar_le_one {d c : ℝ} (hd : 0 < d) (hc0 : 0 < c) (s : State) : Ustar d c s ≤ 1 := by
  cases s with
  | mk ph bel bl bh =>
    cases ph <;> dsimp [Ustar]
    · split_ifs
      · dsimp [Uon]; linarith
      · exact (UN_le_max hd hc0).trans (max_le bh (by linarith))
    · split_ifs with hmid
      · dsimp [Upun]
        rw [ite_eq_right (not_le.mpr hmid.1), ite_eq_right (not_le.mpr hmid.2)]
        dsimp [Kpun]
        rw [ite_eq_left hmid]
        have hK_nn : 0 ≤ 2 * (pStar - bel) / (pStar * (1 - bel)) :=
          div_nonneg (by linarith [hmid.2])
            (le_of_lt (mul_pos (by simp [pStar]) (by simp [pStar] at hmid; linarith)))
        have : 0 ≤ bel * (1 - pStar) / pStar :=
          div_nonneg (mul_nonneg bl (by simp [pStar]; norm_num)) (by simp [pStar]; norm_num)
        nlinarith
      · exact (UN_le_max hd hc0).trans (max_le bh (by linarith))
    · exact (UN_le_max hd hc0).trans (max_le bh (by linarith))

theorem sender_no_gain_all_horizons {H : Type} {d c : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000)
    (upd : H → (s : State) → Experiment s.belief d → ℝ → H) :
    ∀ (T : ℕ) (s : State) (h : H) (σ' : H → SenderStrat d),
      payoffS_hist d c upd T σ' (tauStar d) s h ≤ Vstar d c s
  | 0, s, _, _ => Vstar_nonneg hd0 hc0 hc_hi s
  | T + 1, s, h, σ' => by
      dsimp only [payoffS_hist]
      let μ := σ' h s
      have hih : μ.dist.expect (fun q =>
          match tauStar d s μ q with
          | ActionR.stopL => (0 : ℝ)
          | ActionR.stopR => 1
          | ActionR.wait  => payoffS_hist d c upd T σ' (tauStar d) (nextState s μ q) (upd h s μ q)) ≤
        μ.dist.expect (fun q =>
          match tauStar d s μ q with
          | ActionR.stopL => (0 : ℝ)
          | ActionR.stopR => 1
          | ActionR.wait  => Vstar d c (nextState s μ q)) := by
        apply μ.dist.expect_mono
        intro x _
        cases tauStar d s μ x.2 with
        | stopL => exact le_rfl
        | stopR => exact le_rfl
        | wait => exact sender_no_gain_all_horizons hd0 hd1 hc0 hc_hi upd T (nextState s μ x.2) (upd h s μ x.2) σ'
      have hone_shot :
          -c * info s.belief μ.dist +
          μ.dist.expect (fun q =>
            match tauStar d s μ q with
            | ActionR.stopL => (0 : ℝ)
            | ActionR.stopR => 1
            | ActionR.wait  => Vstar d c (nextState s μ q)) ≤ Vstar d c s := by
        cases hph : s.phase with
        | N =>
            have hEq : μ.dist.expect (fun q =>
                match tauStar d s μ q with
                | ActionR.stopL => (0 : ℝ)
                | ActionR.stopR => 1
                | ActionR.wait  => Vstar d c (nextState s μ q)) =
              μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) := by
              congr 1; funext q; simp [tauStar, hph, recvN]; split_ifs <;> rfl
            rw [hEq]; dsimp [Vstar]; rw [hph]
            exact phaseN_sender_optimal hd0 hc0 s.bel_lo s.bel_hi μ
        | onPath =>
            by_cases hp0 : s.belief = p0
            · conv_rhs => dsimp only [Vstar]; rw [hph, ite_eq_left hp0]
              by_cases hμon : μ.dist.support = [(3 / 16 * d, qL), (3 / 4 * d, qR), (1 - 15 / 16 * d, p0)]
              · have hinfo_on : info s.belief μ.dist = d := info_muOn_eq hp0 μ hμon
                have hval_on : μ.dist.expect (fun q =>
                    match tauStar d s μ q with
                    | ActionR.stopL => (0 : ℝ)
                    | ActionR.stopR => 1
                    | ActionR.wait  => Vstar d c (nextState s μ q)) =
                    (3 / 16 * d) * 0 + (3 / 4 * d) * 1 + (1 - 15 / 16 * d) * Von c := by
                  have hqRL : qR ≠ qL := by simp [qR, qL]; norm_num
                  have hp0L : p0 ≠ qL := by simp [p0, qL]; norm_num
                  have hp0R : p0 ≠ qR := by simp [p0, qR]; norm_num
                  have hL : tauStar d s μ qL = ActionR.stopL := by
                    simp [tauStar, hph, hp0, hμon]
                  have hR : tauStar d s μ qR = ActionR.stopR := by
                    simp [tauStar, hph, hp0, hμon, hqRL]
                  have h0 : tauStar d s μ p0 = ActionR.wait := by
                    simp [tauStar, hph, hp0, hμon, hp0L, hp0R]
                  have hns : Vstar d c (nextState s μ p0) = Von c := by
                    have hp0_mem : 0 ≤ p0 ∧ p0 ≤ 1 := by simp [p0]; norm_num
                    simp [nextState, hp0_mem, nextPhase, hph, hp0, hμon, Vstar]
                  dsimp [FinDist.expect]; rw [hμon]
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                  rw [hL, hR, h0, hns]; ring
                rw [hinfo_on, hval_on]; dsimp only [Von]; linarith
              · -- Off-path deviation in onPath: Receiver routes to punish / stop
                have hlist : μ.dist.expect (fun q =>
                    match tauStar d s μ q with
                    | ActionR.stopL => (0 : ℝ)
                    | ActionR.stopR => 1
                    | ActionR.wait  => Vstar d c (nextState s μ q)) ≤ μ.dist.expect (Vpun c) := by
                  apply μ.dist.expect_mono; intro x hx
                  have hqmem := μ.supp_mem x hx
                  simp only [tauStar, hph, hp0, hμon, ite_true, ite_false]
                  by_cases h1 : x.2 ≤ pMin
                  · simp [h1, Vpun]
                  · by_cases h2 : pStar ≤ x.2
                    · simp [h1, h2, Vpun]
                    · push Not at h1 h2
                      simp [not_le.mpr h1, not_le.mpr h2, nextState, hqmem, nextPhase, hph, hp0, hμon, Vstar, h1, h2]
                have hpun := punish_sender_optimal hc0 hc_hi
                  (show pMin < s.belief by rw [hp0]; simp [pMin, p0]; norm_num)
                  (show s.belief < pStar by rw [hp0]; simp [p0, pStar]; norm_num) μ
                have hVpun_le : Vpun c s.belief ≤ Von c := by
                  rw [hp0]
                  have hVp : Vpun c p0 = p0 / pStar - c * (2 * (pStar - p0) / (pStar * (1 - p0))) := by
                    simp [Vpun, show ¬ p0 ≤ pMin by simp [p0, pMin]; norm_num,
                          show ¬ pStar ≤ p0 by simp [p0, pStar]; norm_num,
                          Kpun, show pMin < p0 by simp [p0, pMin]; norm_num,
                          show p0 < pStar by simp [p0, pStar]; norm_num]
                  rw [hVp]; dsimp [Von]
                  have hK_nn : 0 ≤ 2 * (pStar - p0) / (pStar * (1 - p0)) := by
                    simp [pStar, p0]; linarith
                  have hdiv : p0 / pStar = 10 / 13 := by simp [p0, pStar]; norm_num
                  rw [hdiv]
                  have : c * (2 * (pStar - p0) / (pStar * (1 - p0))) ≥ 0 := mul_nonneg (le_of_lt hc0) hK_nn
                  linarith
                linarith
            · conv_rhs => dsimp only [Vstar]; rw [hph, ite_eq_right hp0]
              have hEq : μ.dist.expect (fun q =>
                  match tauStar d s μ q with
                  | ActionR.stopL => (0 : ℝ)
                  | ActionR.stopR => 1
                  | ActionR.wait  => Vstar d c (nextState s μ q)) =
                μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) := by
                congr 1; funext q; simp [tauStar, hph, hp0, recvN]; split_ifs <;> rfl
              rw [hEq]; exact phaseN_sender_optimal hd0 hc0 s.bel_lo s.bel_hi μ
        | punish =>
            by_cases hmid : pMin < s.belief ∧ s.belief < pStar
            · conv_rhs => dsimp only [Vstar]; rw [hph, ite_eq_left hmid]
              have hle : μ.dist.expect (fun q =>
                  match tauStar d s μ q with
                  | ActionR.stopL => (0 : ℝ)
                  | ActionR.stopR => 1
                  | ActionR.wait  => Vstar d c (nextState s μ q)) ≤ μ.dist.expect (Vpun c) := by
                apply μ.dist.expect_mono; intro x hx
                have hqmem := μ.supp_mem x hx
                simp only [tauStar, hph, hmid, ite_true]
                by_cases h1 : x.2 ≤ pMin
                · simp [h1, Vpun]
                · by_cases h2 : pStar ≤ x.2
                  · simp [h1, h2, Vpun]
                  · push Not at h1 h2
                    simp [not_le.mpr h1, not_le.mpr h2, nextState, hqmem, nextPhase, hph, hmid, h1, h2, Vstar]
              have hpun := punish_sender_optimal hc0 hc_hi hmid.1 hmid.2 μ
              linarith
            · conv_rhs => dsimp only [Vstar]; rw [hph, ite_eq_right hmid]
              have hEq : μ.dist.expect (fun q =>
                  match tauStar d s μ q with
                  | ActionR.stopL => (0 : ℝ)
                  | ActionR.stopR => 1
                  | ActionR.wait  => Vstar d c (nextState s μ q)) =
                μ.dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) := by
                congr 1; funext q; simp [tauStar, hph, hmid, recvN]; split_ifs <;> rfl
              rw [hEq]; exact phaseN_sender_optimal hd0 hc0 s.bel_lo s.bel_hi μ
      linarith

/-- **No Receiver strategy beats `Ustar` at ANY horizon `T` from ANY state `s`.** -/
theorem recv_no_gain_all_horizons {H : Type} {d c : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000)
    (upd : H → (s : State) → Experiment s.belief d → ℝ → H) :
    ∀ (T : ℕ) (s : State) (h : H) (τ' : H → RecvStrat d),
      payoffR_hist d c upd T (sigmaStar d c hd0 hd1) τ' s h ≤ Ustar d c s
  | 0, s, _, _ => Ustar_nonneg hc0 hc_hi s
  | T + 1, s, h, τ' => by
      dsimp only [payoffR_hist]
      let μ := sigmaStar d c hd0 hd1 s
      have hih : μ.dist.expect (fun q =>
          match τ' h s μ q with
          | ActionR.stopL => Uell q
          | ActionR.stopR => Ur q
          | ActionR.wait  => payoffR_hist d c upd T (sigmaStar d c hd0 hd1) τ' (nextState s μ q) (upd h s μ q)) ≤
        μ.dist.expect (fun q =>
          match τ' h s μ q with
          | ActionR.stopL => Uell q
          | ActionR.stopR => Ur q
          | ActionR.wait  => Ustar d c (nextState s μ q)) := by
        apply μ.dist.expect_mono; intro x _
        cases τ' h s μ x.2 with
        | stopL => exact le_rfl
        | stopR => exact le_rfl
        | wait => exact recv_no_gain_all_horizons hd0 hd1 hc0 hc_hi upd T (nextState s μ x.2) (upd h s μ x.2) τ'
      let τ'h : RecvStrat d := τ' h
      change -c * info s.belief μ.dist +
        μ.dist.expect (fun q =>
          match τ'h s μ q with
          | ActionR.stopL => Uell q
          | ActionR.stopR => Ur q
          | ActionR.wait  => payoffR_hist d c upd T (sigmaStar d c hd0 hd1) τ' (nextState s μ q) (upd h s μ q)) ≤
        Ustar d c s
      have hone_shot :
          -c * info s.belief μ.dist +
          μ.dist.expect (fun q =>
            match τ'h s μ q with
            | ActionR.stopL => Uell q
            | ActionR.stopR => Ur q
            | ActionR.wait  => Ustar d c (nextState s μ q)) ≤ Ustar d c s := by
        let τ' := τ'h
        cases hph : s.phase with
        | N =>
            have hμN : μ = senderN d c hd0 s := by dsimp [μ, sigmaStar]; rw [hph]
            rw [hμN]
            have hle : (senderN d c hd0 s).dist.expect (fun q =>
                match τ' s (senderN d c hd0 s) q with
                | ActionR.stopL => Uell q
                | ActionR.stopR => Ur q
                | ActionR.wait  => Ustar d c (nextState s (senderN d c hd0 s) q)) ≤
              (senderN d c hd0 s).dist.expect (fun q => if pHat ≤ q then Ur q else Uell q) := by
              apply (senderN d c hd0 s).dist.expect_mono; intro x hx
              have hqmem := (senderN d c hd0 s).supp_mem x hx
              have hns : Ustar d c (nextState s (senderN d c hd0 s) x.2) = UN d c x.2 := by
                simp [nextState, hqmem, nextPhase, hph, Ustar]
              have hmax_eq : max x.2 (1 - x.2) = if pHat ≤ x.2 then Ur x.2 else Uell x.2 := by
                dsimp [Ur, Uell]; split_ifs with h
                · exact max_eq_left (by simp [pHat] at h; linarith)
                · exact max_eq_right (by simp [pHat] at h; linarith)
              cases τ' s (senderN d c hd0 s) x.2 with
              | stopL => rw [← hmax_eq]; exact le_max_right ..
              | stopR => rw [← hmax_eq]; exact le_max_left ..
              | wait => rw [hns, ← hmax_eq]; exact UN_le_max hd0 hc0
            have hbell := (bellman_phaseN (c := c) hd0 s).2
            conv_rhs => dsimp only [Ustar]; rw [hph]
            linarith
        | onPath =>
            dsimp [Ustar]; rw [hph]
            by_cases hp0 : s.belief = p0
            · rw [if_pos hp0]
              have hμ_supp : μ.dist.support = [(3 / 16 * d, qL), (3 / 4 * d, qR), (1 - 15 / 16 * d, p0)] := by
                dsimp [μ, sigmaStar]; rw [hph, dif_pos hp0]
                cases s with
                | mk ph bel bl bh => dsimp at hp0; subst hp0; rfl
              have hinfo_on : info s.belief μ.dist = d := info_muOn_eq hp0 μ hμ_supp
              have hle : μ.dist.expect (fun q =>
                  match τ' s μ q with
                  | ActionR.stopL => Uell q
                  | ActionR.stopR => Ur q
                  | ActionR.wait  => Ustar d c (nextState s μ q)) ≤
                (3 / 16 * d) * Uell qL + (3 / 4 * d) * Ur qR + (1 - 15 / 16 * d) * Uon c := by
                have hbound : ∀ x ∈ μ.dist.support,
                    (match τ' s μ x.2 with
                     | ActionR.stopL => Uell x.2
                     | ActionR.stopR => Ur x.2
                     | ActionR.wait  => Ustar d c (nextState s μ x.2)) ≤
                    (if x.2 = qL then Uell qL else if x.2 = qR then Ur qR else Uon c) := by
                  intro x hx
                  have hqmem := μ.supp_mem x hx
                  rw [hμ_supp] at hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with heq | heq | heq
                  · have hx2 : x.2 = qL := congrArg Prod.snd heq
                    rw [hx2, if_pos rfl]
                    cases τ' s μ qL with
                    | stopL => exact le_rfl
                    | stopR => simp [Ur, Uell, qL]; norm_num
                    | wait =>
                        have hns : Ustar d c (nextState s μ qL) = UN d c qL := by
                          simp [nextState, show 0 ≤ qL ∧ qL ≤ 1 by simp [qL]; norm_num,
                                nextPhase, hph, hp0, hμ_supp,
                                show qL ≠ p0 by simp [qL, p0]; norm_num, Ustar]
                        rw [hns]
                        exact (UN_le_max hd0 hc0).trans (by simp [Uell, qL]; norm_num)
                  · have hx2 : x.2 = qR := congrArg Prod.snd heq
                    rw [hx2, if_neg (show qR ≠ qL by simp [qR, qL]; norm_num), if_pos rfl]
                    cases τ' s μ qR with
                    | stopL => simp [Ur, Uell, qR]; norm_num
                    | stopR => exact le_rfl
                    | wait =>
                        have hns : Ustar d c (nextState s μ qR) = UN d c qR := by
                          simp [nextState, show 0 ≤ qR ∧ qR ≤ 1 by simp [qR]; norm_num,
                                nextPhase, hph, hp0, hμ_supp,
                                show qR ≠ p0 by simp [qR, p0]; norm_num, Ustar]
                        rw [hns]
                        exact (UN_le_max hd0 hc0).trans (by simp [Ur, qR]; norm_num)
                  · have hx2 : x.2 = p0 := congrArg Prod.snd heq
                    rw [hx2, if_neg (show p0 ≠ qL by simp [p0, qL]; norm_num),
                        if_neg (show p0 ≠ qR by simp [p0, qR]; norm_num)]
                    cases τ' s μ p0 with
                    | stopL => simp [Uell, Uon, p0]; linarith
                    | stopR => simp [Ur, Uon, p0]; linarith
                    | wait =>
                        have hns : Ustar d c (nextState s μ p0) = Uon c := by
                          simp [nextState, show 0 ≤ p0 ∧ p0 ≤ 1 by simp [p0]; norm_num,
                                nextPhase, hph, hp0, hμ_supp, Ustar]
                        rw [hns]
                have h1 := μ.dist.expect_mono (fun q =>
                    match τ' s μ q with
                    | ActionR.stopL => Uell q
                    | ActionR.stopR => Ur q
                    | ActionR.wait  => Ustar d c (nextState s μ q))
                  (fun q => if q = qL then Uell qL else if q = qR then Ur qR else Uon c)
                  hbound
                have hrhs : μ.dist.expect (fun q => if q = qL then Uell qL else if q = qR then Ur qR else Uon c) =
                    (3 / 16 * d) * Uell qL + (3 / 4 * d) * Ur qR + (1 - 15 / 16 * d) * Uon c := by
                  have hqRL : qR ≠ qL := by simp [qR, qL]; norm_num
                  have hp0L : p0 ≠ qL := by simp [p0, qL]; norm_num
                  have hp0R : p0 ≠ qR := by simp [p0, qR]; norm_num
                  dsimp only [FinDist.expect]; rw [hμ_supp]
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ite_true]
                  rw [ite_eq_right hqRL, ite_eq_right hp0L, ite_eq_right hp0R]
                  ring
                exact h1.trans (le_of_eq hrhs)
              rw [hinfo_on]
              have hval : -c * d + ((3 / 16 * d) * Uell qL + (3 / 4 * d) * Ur qR + (1 - 15 / 16 * d) * Uon c) = Uon c := by
                dsimp [Uon, Uell, Ur, qL, qR]; ring
              calc -c * d + μ.dist.expect (fun q =>
                      match τ' s μ q with
                      | ActionR.stopL => Uell q
                      | ActionR.stopR => Ur q
                      | ActionR.wait  => Ustar d c (nextState s μ q))
                _ ≤ -c * d + ((3 / 16 * d) * Uell qL + (3 / 4 * d) * Ur qR + (1 - 15 / 16 * d) * Uon c) :=
                      add_le_add_right hle _
                _ = Uon c := hval
            · have hμN : μ = senderN d c hd0 s := by dsimp [μ, sigmaStar]; rw [hph, dite_eq_right hp0]
              rw [hμN, ite_eq_right hp0]
              have hle : (senderN d c hd0 s).dist.expect (fun q =>
                  match τ' s (senderN d c hd0 s) q with
                  | ActionR.stopL => Uell q
                  | ActionR.stopR => Ur q
                  | ActionR.wait  => Ustar d c (nextState s (senderN d c hd0 s) q)) ≤
                (senderN d c hd0 s).dist.expect (fun q => if pHat ≤ q then Ur q else Uell q) := by
                apply (senderN d c hd0 s).dist.expect_mono; intro x hx
                have hqmem := (senderN d c hd0 s).supp_mem x hx
                have hmax_eq : max x.2 (1 - x.2) = if pHat ≤ x.2 then Ur x.2 else Uell x.2 := by
                  dsimp [Ur, Uell]; split_ifs with h
                  · exact max_eq_left (by simp [pHat] at h; linarith)
                  · exact max_eq_right (by simp [pHat] at h; linarith)
                cases τ' s (senderN d c hd0 s) x.2 with
                | stopL => rw [← hmax_eq]; exact le_max_right ..
                | stopR => rw [← hmax_eq]; exact le_max_left ..
                | wait =>
                    rw [← hmax_eq]
                    have hns : Ustar d c (nextState s (senderN d c hd0 s) x.2) = UN d c x.2 := by
                      simp [nextState, hqmem, nextPhase, hph, hp0, Ustar]
                    rw [hns]
                    exact UN_le_max hd0 hc0
              have hbell := (bellman_phaseN (c := c) hd0 s).2
              exact (add_le_add_right hle _).trans (le_of_eq hbell)
        | punish =>
            dsimp [Ustar]; rw [hph]
            by_cases hmid : pMin < s.belief ∧ s.belief < pStar
            · rw [if_pos hmid]
              have hp0 : 0 < s.belief := by simp [pMin] at hmid; linarith
              have hp1 : s.belief < 1 := by simp [pStar] at hmid; linarith
              have hμP : μ = muPun s.belief d hp0 hp1 hmid.2 hd0 := by
                dsimp [μ, sigmaStar]; rw [hph, dif_pos hmid]
              rw [hμP]
              have hle : (muPun s.belief d hp0 hp1 hmid.2 hd0).dist.expect (fun q =>
                  match τ' s (muPun s.belief d hp0 hp1 hmid.2 hd0) q with
                  | ActionR.stopL => Uell q
                  | ActionR.stopR => Ur q
                  | ActionR.wait  => Ustar d c (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) q)) ≤
                (muPun s.belief d hp0 hp1 hmid.2 hd0).dist.expect (Upun c) := by
                apply (muPun s.belief d hp0 hp1 hmid.2 hd0).dist.expect_mono; intro x hx
                have hqmem := (muPun s.belief d hp0 hp1 hmid.2 hd0).supp_mem x hx
                simp only [muPun, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with heq | heq | heq
                · have hx2 : x.2 = 0 := congrArg Prod.snd heq
                  rw [hx2]; have hU0 : Upun c 0 = 1 := by simp [Upun, pMin]
                  rw [hU0]
                  cases τ' s (muPun s.belief d hp0 hp1 hmid.2 hd0) 0 with
                  | stopL => simp [Uell]
                  | stopR => simp [Ur]
                  | wait =>
                      have hns : Ustar d c (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) 0) = UN d c 0 := by
                        simp [nextState, nextPhase, hph, hmid, show ¬ pMin < 0 by simp [pMin], Ustar]
                      rw [hns]
                      exact (UN_le_max hd0 hc0).trans (by norm_num)
                · have hx2 : x.2 = pStar := congrArg Prod.snd heq
                  rw [hx2]; have hUS : Upun c pStar = pStar := by
                    simp [Upun, show ¬ pStar ≤ pMin by simp [pStar, pMin]; norm_num]
                  rw [hUS]
                  cases τ' s (muPun s.belief d hp0 hp1 hmid.2 hd0) pStar with
                  | stopL => simp [Uell, pStar]; norm_num
                  | stopR => simp [Ur]
                  | wait =>
                      have hns : Ustar d c (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) pStar) = UN d c pStar := by
                        simp [nextState, show 0 ≤ pStar ∧ pStar ≤ 1 by simp [pStar]; norm_num,
                              nextPhase, hph, hmid, Ustar]
                      rw [hns]
                      exact (UN_le_max hd0 hc0).trans (by simp [pStar]; norm_num)
                · have hx2 : x.2 = s.belief := congrArg Prod.snd heq
                  rw [hx2]
                  have hmax := Upun_ge_max hc0 hc_hi hmid.1 hmid.2
                  cases τ' s (muPun s.belief d hp0 hp1 hmid.2 hd0) s.belief with
                  | stopL => exact (le_max_right ..).trans hmax
                  | stopR => exact (le_max_left ..).trans hmax
                  | wait =>
                      have hns : Ustar d c (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) s.belief) = Upun c s.belief := by
                        simp [nextState, s.bel_lo, s.bel_hi, nextPhase, hph, hmid, Ustar]
                      rw [hns]
              have hbell := (bellman_punish (c := c) hmid.1 hmid.2 hd0).2
              exact (add_le_add_right hle _).trans (le_of_eq hbell)
            · have hμN : μ = senderN d c hd0 s := by dsimp [μ, sigmaStar]; rw [hph, dite_eq_right hmid]
              rw [hμN, ite_eq_right hmid]
              have hle : (senderN d c hd0 s).dist.expect (fun q =>
                  match τ' s (senderN d c hd0 s) q with
                  | ActionR.stopL => Uell q
                  | ActionR.stopR => Ur q
                  | ActionR.wait  => Ustar d c (nextState s (senderN d c hd0 s) q)) ≤
                (senderN d c hd0 s).dist.expect (fun q => if pHat ≤ q then Ur q else Uell q) := by
                apply (senderN d c hd0 s).dist.expect_mono; intro x hx
                have hqmem := (senderN d c hd0 s).supp_mem x hx
                have hmax_eq : max x.2 (1 - x.2) = if pHat ≤ x.2 then Ur x.2 else Uell x.2 := by
                  dsimp [Ur, Uell]; split_ifs with h
                  · exact max_eq_left (by simp [pHat] at h; linarith)
                  · exact max_eq_right (by simp [pHat] at h; linarith)
                cases τ' s (senderN d c hd0 s) x.2 with
                | stopL => rw [← hmax_eq]; exact le_max_right ..
                | stopR => rw [← hmax_eq]; exact le_max_left ..
                | wait =>
                    rw [← hmax_eq]
                    have hns : Ustar d c (nextState s (senderN d c hd0 s) x.2) = UN d c x.2 := by
                      dsimp only [nextState]; rw [dite_eq_left hqmem]
                      simp only [nextPhase, hph, Ustar]
                      rw [ite_eq_right (fun h => hmid ⟨h.1, h.2.1⟩)]
                    rw [hns]
                    exact UN_le_max hd0 hc0
              have hbell := (bellman_phaseN (c := c) hd0 s).2
              exact (add_le_add_right hle _).trans (le_of_eq hbell)
      linarith

/-! ### 7. Exact convergence of finite-horizon payoffs on (σ*, τ*) -/

lemma payoff_phaseN_eq {d c : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (s : State) (hph : s.phase = Phase.N) :
    ∀ T : ℕ, 1 ≤ T →
      payoffS d c T (sigmaStar d c hd0 hd1) (tauStar d) s = Vstar d c s ∧
      payoffR d c T (sigmaStar d c hd0 hd1) (tauStar d) s = Ustar d c s := by
  intro T hT
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  dsimp only [payoffS, payoffR, sigmaStar, tauStar, Vstar, Ustar]
  rw [hph]
  have hbell := bellman_phaseN (c := c) hd0 s
  constructor
  · have : (senderN d c hd0 s).dist.expect (fun q =>
        match recvN q with
        | ActionR.stopL => (0 : ℝ)
        | ActionR.stopR => 1
        | ActionR.wait  => payoffS d c T' (sigmaStar d c hd0 hd1) (tauStar d)
            (nextState s (senderN d c hd0 s) q)) =
      (senderN d c hd0 s).dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) := by
      congr 1; funext q; dsimp [recvN]; split_ifs <;> rfl
    rw [this]; exact hbell.1
  · have : (senderN d c hd0 s).dist.expect (fun q =>
        match recvN q with
        | ActionR.stopL => Uell q
        | ActionR.stopR => Ur q
        | ActionR.wait  => payoffR d c T' (sigmaStar d c hd0 hd1) (tauStar d)
            (nextState s (senderN d c hd0 s) q)) =
      (senderN d c hd0 s).dist.expect (fun q => if pHat ≤ q then Ur q else Uell q) := by
      congr 1; funext q; dsimp [recvN]; split_ifs <;> rfl
    rw [this]; exact hbell.2

/-- Geometric gap on `punish` and `onPath`: termination rate is uniformly bounded below! -/
noncomputable def rhoPun (d : ℝ) : ℝ := 1 - 39 / 3200 * d
noncomputable def rhoOn (d : ℝ) : ℝ := 1 - 15 / 16 * d

lemma one_sub_etaPun_le {p d : ℝ} (hpM : pMin < p) (hpS : p < pStar) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    1 - etaPun p d ≤ rhoPun d := by
  dsimp [etaPun, rhoPun]
  have h1 : 39 / 3200 * d ≤ d * pStar * (1 - p) / (2 * (pStar - p)) := by
    rw [le_div_iff₀ (by linarith : 0 < 2 * (pStar - p))]
    simp [pMin, pStar] at hpM hpS ⊢; nlinarith
  have h2 : 39 / 3200 * d ≤ 1 := by linarith
  have : 39 / 3200 * d ≤ min 1 (d * pStar * (1 - p) / (2 * (pStar - p))) := le_min h2 h1
  linarith

theorem on_path_gap_le {d c : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000) :
    ∀ (T : ℕ) (s : State),
      0 ≤ Vstar d c s - payoffS d c T (sigmaStar d c hd0 hd1) (tauStar d) s ∧
      Vstar d c s - payoffS d c T (sigmaStar d c hd0 hd1) (tauStar d) s ≤ (max (rhoPun d) (rhoOn d)) ^ T ∧
      0 ≤ Ustar d c s - payoffR d c T (sigmaStar d c hd0 hd1) (tauStar d) s ∧
      Ustar d c s - payoffR d c T (sigmaStar d c hd0 hd1) (tauStar d) s ≤ (max (rhoPun d) (rhoOn d)) ^ T := by
  let ρ := max (rhoPun d) (rhoOn d)
  have hρ_nn : 0 ≤ ρ := le_trans (by dsimp [rhoPun]; linarith) (le_max_left ..)
  have hρ_pun : rhoPun d ≤ ρ := le_max_left ..
  have hρ_on : rhoOn d ≤ ρ := le_max_right ..
  intro T
  induction T with
  | zero =>
      intro s
      simp only [payoffS, payoffR, sub_zero, pow_zero]
      exact ⟨Vstar_nonneg hd0 hc0 hc_hi s, Vstar_le_one hd0 hc0 s,
             Ustar_nonneg hc0 hc_hi s, Ustar_le_one hd0 hc0 s⟩
  | succ T ih =>
      intro s
      have hS_nn : 0 ≤ Vstar d c s - payoffS d c (T + 1) (sigmaStar d c hd0 hd1) (tauStar d) s := by
        have hEq : ∀ n s', payoffS d c n (sigmaStar d c hd0 hd1) (tauStar d) s' =
            payoffS_hist (H := Unit) d c (fun _ _ _ _ => ()) n (fun _ => sigmaStar d c hd0 hd1) (tauStar d) s' () := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ihn =>
              intro s'
              dsimp only [payoffS, payoffS_hist]
              congr 1; congr 1; funext q
              cases tauStar d s' (sigmaStar d c hd0 hd1 s') q <;> first | rfl | exact ihn _
        rw [hEq (T + 1) s]
        linarith [sender_no_gain_all_horizons (H := Unit) hd0 hd1 hc0 hc_hi (fun _ _ _ _ => ()) (T + 1) s () (fun _ => sigmaStar d c hd0 hd1)]
      have hR_nn : 0 ≤ Ustar d c s - payoffR d c (T + 1) (sigmaStar d c hd0 hd1) (tauStar d) s := by
        have hEq : ∀ n s', payoffR d c n (sigmaStar d c hd0 hd1) (tauStar d) s' =
            payoffR_hist (H := Unit) d c (fun _ _ _ _ => ()) n (sigmaStar d c hd0 hd1) (fun _ => tauStar d) s' () := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ihn =>
              intro s'
              dsimp only [payoffR, payoffR_hist]
              congr 1; congr 1; funext q
              cases tauStar d s' (sigmaStar d c hd0 hd1 s') q <;> first | rfl | exact ihn _
        rw [hEq (T + 1) s]
        linarith [recv_no_gain_all_horizons (H := Unit) hd0 hd1 hc0 hc_hi (fun _ _ _ _ => ()) (T + 1) s () (fun _ => tauStar d)]
      refine ⟨hS_nn, ?_, hR_nn, ?_⟩
      · cases hph : s.phase with
        | N =>
            have h := (payoff_phaseN_eq (d := d) (c := c) hd0 hd1 s hph (T + 1) (by omega)).1
            rw [h, sub_self]; exact pow_nonneg hρ_nn _
        | onPath =>
            by_cases hp0 : s.belief = p0
            · have hμ_supp : (sigmaStar d c hd0 hd1 s).dist.support =
                  [(3 / 16 * d, qL), (3 / 4 * d, qR), (1 - 15 / 16 * d, p0)] := by
                dsimp [sigmaStar]; rw [hph, dif_pos hp0]
                cases s with | mk ph bel bl bh => dsimp at hp0; subst hp0; rfl
              have hinfo_on : info s.belief (sigmaStar d c hd0 hd1 s).dist = d :=
                info_muOn_eq hp0 (sigmaStar d c hd0 hd1 s) hμ_supp
              have hpay : payoffS d c (T + 1) (sigmaStar d c hd0 hd1) (tauStar d) s =
                  -c * d + (3 / 16 * d) * 0 + (3 / 4 * d) * 1 +
                  (1 - 15 / 16 * d) * payoffS d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (sigmaStar d c hd0 hd1 s) p0) := by
                have hqRL : qR ≠ qL := by simp [qR, qL]; norm_num
                have hp0L : p0 ≠ qL := by simp [p0, qL]; norm_num
                have hp0R : p0 ≠ qR := by simp [p0, qR]; norm_num
                have hL : tauStar d s (sigmaStar d c hd0 hd1 s) qL = ActionR.stopL := by
                  simp [tauStar, hph, hp0, hμ_supp]
                have hR : tauStar d s (sigmaStar d c hd0 hd1 s) qR = ActionR.stopR := by
                  simp [tauStar, hph, hp0, hμ_supp, hqRL]
                have h0 : tauStar d s (sigmaStar d c hd0 hd1 s) p0 = ActionR.wait := by
                  simp [tauStar, hph, hp0, hμ_supp, hp0L, hp0R]
                dsimp only [payoffS]; rw [hinfo_on]; dsimp [FinDist.expect]; rw [hμ_supp]
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [hL, hR, h0]; ring
              have hns : Vstar d c (nextState s (sigmaStar d c hd0 hd1 s) p0) = Von c := by
                simp [nextState, show 0 ≤ p0 ∧ p0 ≤ 1 by simp [p0]; norm_num,
                      nextPhase, hph, hp0, hμ_supp, Vstar]
              have hV_eq : Vstar d c s = -c * d + (3 / 16 * d) * 0 + (3 / 4 * d) * 1 + (1 - 15 / 16 * d) * Von c := by
                dsimp [Vstar]; rw [hph, if_pos hp0]; dsimp [Von]; ring
              rw [hV_eq, hpay]
              have hgap_eq :
                  (-c * d + 3 / 16 * d * 0 + 3 / 4 * d * 1 + (1 - 15 / 16 * d) * Von c) -
                  (-c * d + 3 / 16 * d * 0 + 3 / 4 * d * 1 + (1 - 15 / 16 * d) * payoffS d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (sigmaStar d c hd0 hd1 s) p0)) =
                  (1 - 15 / 16 * d) * (Vstar d c (nextState s (sigmaStar d c hd0 hd1 s) p0) -
                    payoffS d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (sigmaStar d c hd0 hd1 s) p0)) := by
                rw [hns]; ring
              rw [hgap_eq]
              have hih := (ih (nextState s (sigmaStar d c hd0 hd1 s) p0)).2.1
              have h1 : (1 - 15 / 16 * d) ≤ ρ := hρ_on
              have h2 := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - 15 / 16 * d)
              have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ_nn T)
              linarith [show ρ * ρ ^ T = ρ ^ (T + 1) by ring]
            · -- onPath with p ≠ p0 behaves identically to Phase N (terminates in 1 step!)
              have hpay : payoffS d c (T + 1) (sigmaStar d c hd0 hd1) (tauStar d) s = Vstar d c s := by
                dsimp only [payoffS, sigmaStar, tauStar, Vstar]; rw [hph, dif_neg hp0, if_neg hp0]
                have hEq : (senderN d c hd0 s).dist.expect (fun q =>
                    match (if s.belief = p0 then
                      (if (senderN d c hd0 s).dist.support = [(3 / 16 * d, qL), (3 / 4 * d, qR), (1 - 15 / 16 * d, p0)]
                       then if q = qL then ActionR.stopL else if q = qR then ActionR.stopR else ActionR.wait
                       else if q ≤ pMin then ActionR.stopL else if pStar ≤ q then ActionR.stopR else ActionR.wait)
                    else recvN q) with
                    | ActionR.stopL => (0 : ℝ) | ActionR.stopR => 1
                    | ActionR.wait => payoffS d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (senderN d c hd0 s) q)) =
                  (senderN d c hd0 s).dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) := by
                  congr 1; funext q; rw [ite_eq_right hp0]; dsimp [recvN]; split_ifs <;> rfl
                rw [hEq]; exact (bellman_phaseN (c := c) hd0 s).1
              rw [hpay, sub_self]; exact pow_nonneg hρ_nn _
        | punish =>
            by_cases hmid : pMin < s.belief ∧ s.belief < pStar
            · have hp0 : 0 < s.belief := by simp [pMin] at hmid; linarith
              have hp1 : s.belief < 1 := by simp [pStar] at hmid; linarith
              have hμP : sigmaStar d c hd0 hd1 s = muPun s.belief d hp0 hp1 hmid.2 hd0 := by
                dsimp [sigmaStar]; rw [hph, dif_pos hmid]
              have hbell := (bellman_punish (c := c) hmid.1 hmid.2 hd0).1
              have hgap : Vstar d c s - payoffS d c (T + 1) (sigmaStar d c hd0 hd1) (tauStar d) s =
                  (1 - etaPun s.belief d) * (Vstar d c (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) s.belief) -
                    payoffS d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) s.belief)) := by
                dsimp only [payoffS]; rw [hμP]
                have hVs : Vstar d c s = Vpun c s.belief := by dsimp [Vstar]; rw [hph, ite_eq_left hmid]
                rw [hVs, ← hbell]
                have hns : Vstar d c (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) s.belief) = Vpun c s.belief := by
                  simp [nextState, s.bel_lo, s.bel_hi, nextPhase, hph, hmid, Vstar]
                rw [hns]
                dsimp [muPun, FinDist.expect]
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                  tauStar, hph, hmid, ite_true]
                rw [if_pos (show (0 : ℝ) ≤ pMin by simp [pMin]),
                    if_neg (show ¬ pStar ≤ pMin by simp [pStar, pMin]; norm_num),
                    if_pos (show pStar ≤ pStar from le_rfl),
                    if_neg (show ¬ s.belief ≤ pMin by linarith [hmid.1]),
                    if_neg (show ¬ pStar ≤ s.belief by linarith [hmid.2])]
                simp [Vpun, show (0 : ℝ) ≤ pMin by simp [pMin],
                      show ¬ pStar ≤ pMin by simp [pStar, pMin]; norm_num,
                      show ¬ s.belief ≤ pMin by linarith [hmid.1],
                      show ¬ pStar ≤ s.belief by linarith [hmid.2]]
                ring
              rw [hgap]
              have hih := (ih (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) s.belief)).2.1
              have h1 := (one_sub_etaPun_le hmid.1 hmid.2 hd0 hd1).trans hρ_pun
              have hη1 : etaPun s.belief d ≤ 1 := min_le_left ..
              have h2 := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - etaPun s.belief d)
              have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ_nn T)
              linarith [show ρ * ρ ^ T = ρ ^ (T + 1) by ring]
            · -- punish outside (pMin, pStar) behaves identically to Phase N
              have hpay : payoffS d c (T + 1) (sigmaStar d c hd0 hd1) (tauStar d) s = Vstar d c s := by
                dsimp only [payoffS, sigmaStar, tauStar, Vstar]; rw [hph, dif_neg hmid, if_neg hmid]
                have hEq : (senderN d c hd0 s).dist.expect (fun q =>
                    match (if pMin < s.belief ∧ s.belief < pStar then
                      (if q ≤ pMin then ActionR.stopL else if pStar ≤ q then ActionR.stopR else ActionR.wait)
                    else recvN q) with
                    | ActionR.stopL => (0 : ℝ) | ActionR.stopR => 1
                    | ActionR.wait => payoffS d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (senderN d c hd0 s) q)) =
                  (senderN d c hd0 s).dist.expect (fun q => if pHat ≤ q then (1 : ℝ) else 0) := by
                  congr 1; funext q; rw [ite_eq_right hmid]; dsimp [recvN]; split_ifs <;> rfl
                rw [hEq]; exact (bellman_phaseN (c := c) hd0 s).1
              rw [hpay, sub_self]; exact pow_nonneg hρ_nn _
      · -- Receiver gap (identical 3-case argument)
        cases hph : s.phase with
        | N =>
            have h := (payoff_phaseN_eq (d := d) (c := c) hd0 hd1 s hph (T + 1) (by omega)).2
            rw [h, sub_self]; exact pow_nonneg hρ_nn _
        | onPath =>
            by_cases hp0 : s.belief = p0
            · have hμ_supp : (sigmaStar d c hd0 hd1 s).dist.support =
                  [(3 / 16 * d, qL), (3 / 4 * d, qR), (1 - 15 / 16 * d, p0)] := by
                dsimp [sigmaStar]; rw [hph, dif_pos hp0]
                cases s with | mk ph bel bl bh => dsimp at hp0; subst hp0; rfl
              have hinfo_on : info s.belief (sigmaStar d c hd0 hd1 s).dist = d :=
                info_muOn_eq hp0 (sigmaStar d c hd0 hd1 s) hμ_supp
              have hpay : payoffR d c (T + 1) (sigmaStar d c hd0 hd1) (tauStar d) s =
                  -c * d + (3 / 16 * d) * Uell qL + (3 / 4 * d) * Ur qR +
                  (1 - 15 / 16 * d) * payoffR d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (sigmaStar d c hd0 hd1 s) p0) := by
                have hqRL : qR ≠ qL := by simp [qR, qL]; norm_num
                have hp0L : p0 ≠ qL := by simp [p0, qL]; norm_num
                have hp0R : p0 ≠ qR := by simp [p0, qR]; norm_num
                have hL : tauStar d s (sigmaStar d c hd0 hd1 s) qL = ActionR.stopL := by
                  simp [tauStar, hph, hp0, hμ_supp]
                have hR : tauStar d s (sigmaStar d c hd0 hd1 s) qR = ActionR.stopR := by
                  simp [tauStar, hph, hp0, hμ_supp, hqRL]
                have h0 : tauStar d s (sigmaStar d c hd0 hd1 s) p0 = ActionR.wait := by
                  simp [tauStar, hph, hp0, hμ_supp, hp0L, hp0R]
                dsimp only [payoffR]; rw [hinfo_on]; dsimp [FinDist.expect]; rw [hμ_supp]
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [hL, hR, h0]; ring
              have hns : Ustar d c (nextState s (sigmaStar d c hd0 hd1 s) p0) = Uon c := by
                simp [nextState, show 0 ≤ p0 ∧ p0 ≤ 1 by simp [p0]; norm_num,
                      nextPhase, hph, hp0, hμ_supp, Ustar]
              have hU_eq : Ustar d c s = -c * d + (3 / 16 * d) * Uell qL + (3 / 4 * d) * Ur qR + (1 - 15 / 16 * d) * Uon c := by
                dsimp [Ustar]; rw [hph, if_pos hp0]; dsimp [Uon, Uell, Ur, qL, qR]; ring
              rw [hU_eq, hpay]
              have hgap_eq :
                  (-c * d + 3 / 16 * d * Uell qL + 3 / 4 * d * Ur qR + (1 - 15 / 16 * d) * Uon c) -
                  (-c * d + 3 / 16 * d * Uell qL + 3 / 4 * d * Ur qR + (1 - 15 / 16 * d) * payoffR d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (sigmaStar d c hd0 hd1 s) p0)) =
                  (1 - 15 / 16 * d) * (Ustar d c (nextState s (sigmaStar d c hd0 hd1 s) p0) -
                    payoffR d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (sigmaStar d c hd0 hd1 s) p0)) := by
                rw [hns]; ring
              rw [hgap_eq]
              have hih := (ih (nextState s (sigmaStar d c hd0 hd1 s) p0)).2.2.2
              have h2 := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - 15 / 16 * d)
              have h3 := mul_le_mul_of_nonneg_right hρ_on (pow_nonneg hρ_nn T)
              have h4 : 1 - 15 / 16 * d = rhoOn d := rfl
              rw [h4] at h2 ⊢
              linarith [show ρ * ρ ^ T = ρ ^ (T + 1) by ring]
            · have hpay : payoffR d c (T + 1) (sigmaStar d c hd0 hd1) (tauStar d) s = Ustar d c s := by
                dsimp only [payoffR, sigmaStar, tauStar, Ustar]; rw [hph, dif_neg hp0, if_neg hp0]
                have hEq : (senderN d c hd0 s).dist.expect (fun q =>
                    match (if s.belief = p0 then
                      (if (senderN d c hd0 s).dist.support = [(3 / 16 * d, qL), (3 / 4 * d, qR), (1 - 15 / 16 * d, p0)]
                       then if q = qL then ActionR.stopL else if q = qR then ActionR.stopR else ActionR.wait
                       else if q ≤ pMin then ActionR.stopL else if pStar ≤ q then ActionR.stopR else ActionR.wait)
                    else recvN q) with
                    | ActionR.stopL => Uell q | ActionR.stopR => Ur q
                    | ActionR.wait => payoffR d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (senderN d c hd0 s) q)) =
                  (senderN d c hd0 s).dist.expect (fun q => if pHat ≤ q then Ur q else Uell q) := by
                  congr 1; funext q; rw [ite_eq_right hp0]; dsimp [recvN]; split_ifs <;> rfl
                rw [hEq]; exact (bellman_phaseN (c := c) hd0 s).2
              rw [hpay, sub_self]; exact pow_nonneg hρ_nn _
        | punish =>
            by_cases hmid : pMin < s.belief ∧ s.belief < pStar
            · have hp0 : 0 < s.belief := by simp [pMin] at hmid; linarith
              have hp1 : s.belief < 1 := by simp [pStar] at hmid; linarith
              have hμP : sigmaStar d c hd0 hd1 s = muPun s.belief d hp0 hp1 hmid.2 hd0 := by
                dsimp [sigmaStar]; rw [hph, dif_pos hmid]
              have hbell := (bellman_punish (c := c) hmid.1 hmid.2 hd0).2
              have hgap : Ustar d c s - payoffR d c (T + 1) (sigmaStar d c hd0 hd1) (tauStar d) s =
                  (1 - etaPun s.belief d) * (Ustar d c (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) s.belief) -
                    payoffR d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) s.belief)) := by
                dsimp only [payoffR]; rw [hμP]
                have hUs : Ustar d c s = Upun c s.belief := by dsimp [Ustar]; rw [hph, ite_eq_left hmid]
                rw [hUs, ← hbell]
                have hns : Ustar d c (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) s.belief) = Upun c s.belief := by
                  simp [nextState, s.bel_lo, s.bel_hi, nextPhase, hph, hmid, Ustar]
                rw [hns]
                dsimp [muPun, FinDist.expect]
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                  tauStar, hph, hmid, ite_true]
                rw [if_pos (show (0 : ℝ) ≤ pMin by simp [pMin]),
                    if_neg (show ¬ pStar ≤ pMin by simp [pStar, pMin]; norm_num),
                    if_pos (show pStar ≤ pStar from le_rfl),
                    if_neg (show ¬ s.belief ≤ pMin by linarith [hmid.1]),
                    if_neg (show ¬ pStar ≤ s.belief by linarith [hmid.2])]
                simp [Upun, Uell, Ur, show (0 : ℝ) ≤ pMin by simp [pMin],
                      show ¬ pStar ≤ pMin by simp [pStar, pMin]; norm_num,
                      show ¬ s.belief ≤ pMin by linarith [hmid.1],
                      show ¬ pStar ≤ s.belief by linarith [hmid.2]]
                ring
              rw [hgap]
              have hih := (ih (nextState s (muPun s.belief d hp0 hp1 hmid.2 hd0) s.belief)).2.2.2
              have h1 := (one_sub_etaPun_le hmid.1 hmid.2 hd0 hd1).trans hρ_pun
              have hη1 : etaPun s.belief d ≤ 1 := min_le_left ..
              have h2 := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - etaPun s.belief d)
              have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ_nn T)
              linarith [show ρ * ρ ^ T = ρ ^ (T + 1) by ring]
            · have hpay : payoffR d c (T + 1) (sigmaStar d c hd0 hd1) (tauStar d) s = Ustar d c s := by
                dsimp only [payoffR, sigmaStar, tauStar, Ustar]; rw [hph, dif_neg hmid, if_neg hmid]
                have hEq : (senderN d c hd0 s).dist.expect (fun q =>
                    match (if pMin < s.belief ∧ s.belief < pStar then
                      (if q ≤ pMin then ActionR.stopL else if pStar ≤ q then ActionR.stopR else ActionR.wait)
                    else recvN q) with
                    | ActionR.stopL => Uell q | ActionR.stopR => Ur q
                    | ActionR.wait => payoffR d c T (sigmaStar d c hd0 hd1) (tauStar d) (nextState s (senderN d c hd0 s) q)) =
                  (senderN d c hd0 s).dist.expect (fun q => if pHat ≤ q then Ur q else Uell q) := by
                  congr 1; funext q; rw [ite_eq_right hmid]; dsimp [recvN]; split_ifs <;> rfl
                rw [hEq]; exact (bellman_phaseN (c := c) hd0 s).2
              rw [hpay, sub_self]; exact pow_nonneg hρ_nn _

/-! ### 8. Master Equilibrium Theorem + Limit + Corollary 1 Disproof -/

/-- **Main Equilibrium Theorem:** For EVERY period length `0 < d ≤ 1` and EVERY
    information-proportional cost `0 < c ≤ 1/1000000`, `(sigmaStar, tauStar)` IS
    an equilibrium (without discounting!) with value functions `(Vstar, Ustar)`. -/
theorem profile_is_equilibrium {d c : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hc0 : 0 < c) (hc_hi : c ≤ 1 / 1000000) :
    IsEquilibrium d c (sigmaStar d c hd0 hd1) (tauStar d) (Vstar d c) (Ustar d c) := by
  let ρ := max (rhoPun d) (rhoOn d)
  have hρ_nn : 0 ≤ ρ := le_trans (by dsimp [rhoPun]; linarith) (le_max_left ..)
  have hρ_lt : ρ < 1 := max_lt (by dsimp [rhoPun]; linarith) (by dsimp [rhoOn]; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s ε hε
    obtain ⟨T0, hT0⟩ := geom_tendsto_zero hρ_nn hρ_lt hε
    refine ⟨T0, fun T hT => ?_⟩
    have ⟨hnn, hle, _, _⟩ := on_path_gap_le hd0 hd1 hc0 hc_hi T s
    rw [abs_sub_comm, abs_of_nonneg hnn]
    exact lt_of_le_of_lt hle (hT0 T hT)
  · intro s ε hε
    obtain ⟨T0, hT0⟩ := geom_tendsto_zero hρ_nn hρ_lt hε
    refine ⟨T0, fun T hT => ?_⟩
    have ⟨_, _, hnn, hle⟩ := on_path_gap_le hd0 hd1 hc0 hc_hi T s
    rw [abs_sub_comm, abs_of_nonneg hnn]
    exact lt_of_le_of_lt hle (hT0 T hT)
  · intro H upd s h σ' T
    exact sender_no_gain_all_horizons hd0 hd1 hc0 hc_hi upd T s h σ'
  · intro H upd s h τ' T
    exact recv_no_gain_all_horizons hd0 hd1 hc0 hc_hi upd T s h τ'

/-- Corollary 1 payoff set membership (for `v = 1`, `u_ℓ^L = 1`, `Ur(p) = p`, `p₀ > p̂`). -/
def inCorollary1 (V U : ℝ) : Prop :=
  ∃ pS : ℝ, p0 ≤ pS ∧ pS ≤ 1 ∧
    V = p0 / pS ∧
    U = (p0 / pS) * Ur pS + ((pS - p0) / pS) * Uell 0

/-- **`(4/5, 17/20)` is strictly outside Corollary 1.** -/
theorem counterexample_outside_corollary1 : ¬ inCorollary1 (4 / 5) (17 / 20) := by
  rintro ⟨pS, hp_lo, _, hV, hU⟩
  have hp_pos : 0 < pS := by simp only [p0] at hp_lo; linarith
  have hp_ne : pS ≠ 0 := ne_of_gt hp_pos
  simp only [p0, Ur, Uell] at hV hU
  have hp_eq : pS = 15 / 16 := by
    have : (4 / 5 : ℝ) * pS = 3 / 4 := by
      have hmul := congrArg (· * pS) hV
      rw [div_mul_cancel₀ _ hp_ne] at hmul
      linarith
    linarith
  rw [hp_eq] at hU
  norm_num at hU

/-- **Headline disproof theorem:** For every `ε > 0` and every `0 < d ≤ 1`, there
    exists `c₀ ∈ (0, 10⁻⁶]` such that for ALL `c ∈ (0, c₀]`, there is an ACTUAL
    non-discounted, arbitrary-history equilibrium `IsEquilibrium d c σ τ V U` of the
    discrete-time persuasion game (print's exact move order, proportional cost,
    interior punishment target `p* = 39/40 < 1`, Phase N Theorem 1 continuation)
    whose payoffs at `(onPath, 3/4)` lie within `ε` of `(4/5, 17/20)`, and `(4/5, 17/20)`
    is NOT in Corollary 1's joint payoff set. -/
theorem ckm_corollary1_disproof {ε d : ℝ} (hε : 0 < ε) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 / 1000000 ∧
      (∀ c, 0 < c → c ≤ c0 →
        ∃ (σ : SenderStrat d) (τ : RecvStrat d) (V U : State → ℝ),
          IsEquilibrium d c σ τ V U ∧
          let s0 : State := ⟨Phase.onPath, p0, by simp [p0]; norm_num, by simp [p0]; norm_num⟩
          |V s0 - 4 / 5| < ε ∧ |U s0 - 17 / 20| < ε) ∧
      ¬ inCorollary1 (4 / 5) (17 / 20) := by
  let c0 := min (1 / 1000000) (ε / 2)
  refine ⟨c0, lt_min (by norm_num) (by linarith), min_le_left .., ?_,
    counterexample_outside_corollary1⟩
  intro c hc0 hcc
  have hc_hi : c ≤ 1 / 1000000 := hcc.trans (min_le_left ..)
  have hce : c ≤ ε / 2 := hcc.trans (min_le_right ..)
  refine ⟨sigmaStar d c hd0 hd1, tauStar d, Vstar d c, Ustar d c,
    profile_is_equilibrium hd0 hd1 hc0 hc_hi, ?_, ?_⟩
  · dsimp [Vstar, Von]; rw [ite_eq_left rfl]
    rw [show 4 / 5 - 16 / 15 * c - 4 / 5 = -(16 / 15 * c) by ring, abs_neg,
        abs_of_pos (by linarith)]
    linarith
  · dsimp [Ustar, Uon]; rw [ite_eq_left rfl]
    rw [show 17 / 20 - 16 / 15 * c - 17 / 20 = -(16 / 15 * c) by ring, abs_neg,
        abs_of_pos (by linarith)]
    linarith

/-- Concrete anti-vacuity instance: `ε = 1/100`, `d = 1/2`. -/
theorem ckm_corollary1_disproof_example :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 / 1000000 ∧
      (∀ c, 0 < c → c ≤ c0 →
        ∃ (σ : SenderStrat (1 / 2)) (τ : RecvStrat (1 / 2)) (V U : State → ℝ),
          IsEquilibrium (1 / 2) c σ τ V U ∧
          let s0 : State := ⟨Phase.onPath, p0, by simp [p0]; norm_num, by simp [p0]; norm_num⟩
          |V s0 - 4 / 5| < 1 / 100 ∧ |U s0 - 17 / 20| < 1 / 100) ∧
      ¬ inCorollary1 (4 / 5) (17 / 20) :=
  ckm_corollary1_disproof (by norm_num) (by norm_num) (by norm_num)

#print axioms phaseN_sender_optimal
#print axioms bellman_phaseN
#print axioms bellman_punish
#print axioms punish_sender_optimal
#print axioms Upun_ge_max
#print axioms sender_no_gain_all_horizons
#print axioms recv_no_gain_all_horizons
#print axioms on_path_gap_le
#print axioms profile_is_equilibrium
#print axioms counterexample_outside_corollary1
#print axioms ckm_corollary1_disproof
#print axioms ckm_corollary1_disproof_example

end CheKimMierendorffGame
