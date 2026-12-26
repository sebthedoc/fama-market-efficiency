import Mathlib

/-!
Lauermann and Wolinsky (2022), Theoretical Economics 17(2), Section 5.2, p. 856. THE STATEMENTS ONLY:
`LW.ItemOne`, `LW.ItemTwoA`, `LW.ItemThree`, `LW.CorollaryOne`, `LW.Conjecture` are propositions, not theorems.

"we conjecture that if the state-dependent participation is Poisson distributed with means given by μ_h and μ_l,
then our characterization results would extend with μ_h/μ_l replacing n_h/n_l."

Characterization results: "Theorem 1 (i.e., items 1, 2a, and 3)" (Proposition 2, p. 850), with a grid (Δ_k > 0,
Theorem 1) and without one (Δ = 0, Proposition 2), and Corollary 1. All sequences of symmetric pure equilibria,
all `v_l ≥ 0`, all limits `r ∈ [0, ∞]`, monotone likelihood ratio in the weak sense.
First price: the highest bid wins, ties are broken uniformly, the winner pays the own bid.

Readings that the print does not write out:
* A bidder who is present believes in state `ω` with weight prior * density * mean, and then faces a
  Poisson(μ_ω) number of rivals. `size_biased` proves that this is the print's rule "invited with probability
  n_ω/N", averaged over a Poisson number `n_ω`.
* `F` is the print's `G_ω({β ≤ p})^n` averaged over the Poisson number, so it counts an empty auction as `≤ p`.
  The expected price is taken given that there is a bidder.
* For `r = ∞` formulas (5) and (6) have no meaning as written; their limit for `r → ∞` is a unit mass at `v_l`
  in state `l` and at `v_h` in state `h`. An atom of the limit is not a point where the limit of `F` is claimed.
* For `Δ = 0`, `F(b + Δ) - F(b - Δ)` is read with the left limit `F(b-)`: the atom at `b`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace LW

/-- the state of the world: the good is worth `v_h` or `v_l` -/
inductive State | h | l
deriving DecidableEq

/-- The primitives of Section 2 of the print, nothing more. -/
structure Prim where
  ρ : State → ℝ
  ρ_pos : ∀ θ, 0 < ρ θ
  ρ_sum : ρ .l + ρ .h = 1
  vh : ℝ
  vl : ℝ
  vl_nonneg : 0 ≤ vl
  v_lt : vl < vh
  lo : ℝ
  hi : ℝ
  lo_lt_hi : lo < hi
  /-- densities of the signal -/
  g : State → ℝ → ℝ
  g_meas : ∀ θ, Measurable (g θ)
  g_pos : ∀ θ, ∀ x ∈ Icc lo hi, 0 < g θ x
  g_int : ∀ θ, ∫ x in Icc lo hi, g θ x = 1
  /-- weak monotone likelihood ratio property -/
  mlrp : MonotoneOn (fun x => g .h x / g .l x) (Icc lo hi)
  right_cont : ∀ x ∈ Ico lo hi, ContinuousWithinAt (fun x => g .h x / g .l x) (Ici x) x
  top_cont : ContinuousWithinAt (fun x => g .h x / g .l x) (Icc lo hi) hi
  low_lt : g .h lo / g .l lo < 1
  lt_high : 1 < g .h hi / g .l hi

namespace Prim
variable (E : Prim)
/-- value of the good in a state -/
def v : State → ℝ | .h => E.vh | .l => E.vl
/-- law of a signal in state `θ` -/
noncomputable def sig (θ : State) : Measure ℝ :=
  (volume.restrict (Icc E.lo E.hi)).withDensity fun x => ENNReal.ofReal (E.g θ x)
/-- `ḡ`, the likelihood ratio at the highest signal -/
noncomputable def gbar : ℝ := E.g .h E.hi / E.g .l E.hi
/-- `ρ = ρ_h / ρ_l` -/
noncomputable def odds : ℝ := E.ρ .h / E.ρ .l
/-- `E[v]` -/
def Ev : ℝ := E.ρ .l * E.vl + E.ρ .h * E.vh
/-- `E[v | x̄, sol]`, formula (4); `v_h` for `r = ∞` -/
noncomputable def Evtop (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then E.vh else (E.vl + E.odds * E.gbar * r.toReal * E.vh) / (1 + E.odds * E.gbar * r.toReal)
/-- the feasible bids `P_Δ`, p. 845 -/
noncomputable def bids (Δ : ℝ) : Set ℝ :=
  if Δ = 0 then Icc 0 E.vh else Icc 0 E.vl ∪ {b | b ≤ E.vh ∧ ∃ j : ℕ, 1 ≤ j ∧ b = E.vl + j * Δ}
end Prim

/-- number of rivals who bid exactly `b` -/
noncomputable def ties (b : ℝ) {n : ℕ} (y : Fin n → ℝ) : ℕ := (Finset.univ.filter fun i => y i = b).card

open Classical in
/-- First-price auction: what a bidder with bid `b` gets on average when the good is worth `v` and the `n`
rivals bid `y`: nothing if a rival bids more, otherwise `v - b` with probability `1 / (1 + number of ties)`. -/
noncomputable def payoff (v b : ℝ) (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  if ∃ i, b < y i then 0 else (v - b) / (ties b y + 1)

/-- the highest of `n` bids, 0 if there is none -/
def top {n : ℕ} (y : Fin n → ℝ) : ℝ := Finset.univ.fold max 0 y

/-- Expectation over a Poisson(`η`) number of bids that are independent with law `μ`. -/
noncomputable def pexp (η : ℝ) (μ : Measure ℝ) (Φ : (n : ℕ) → (Fin n → ℝ) → ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-η) * η ^ n / n.factorial * ∫ y, Φ n y ∂(Measure.pi fun _ : Fin n => μ)

variable (E : Prim)

/-- law of a bid in state `θ` under the strategy `β` -/
noncomputable def law (β : ℝ → ℝ) (θ : State) : Measure ℝ := (E.sig θ).map β

/-- `Pr[θ | x, sol]`, p. 845, with the mean `m θ` in place of `n_θ` -/
noncomputable def post (m : State → ℝ) (θ : State) (x : ℝ) : ℝ :=
  E.ρ θ * E.g θ x * m θ / (E.ρ .l * E.g .l x * m .l + E.ρ .h * E.g .h x * m .h)

/-- `U(b | x, sol)` when all others use `β` -/
noncomputable def U (m : State → ℝ) (β : ℝ → ℝ) (x b : ℝ) : ℝ :=
  post E m .l x * pexp (m .l) (law E β .l) (payoff E.vl b) + post E m .h x * pexp (m .h) (law E β .h) (payoff E.vh b)

/-- Bidding equilibrium, p. 846: symmetric, pure, a best reply for every signal. -/
structure Equilibrium (m : State → ℝ) (Δ : ℝ) (β : ℝ → ℝ) : Prop where
  meas : Measurable β
  feasible : ∀ x ∈ Icc E.lo E.hi, β x ∈ E.bids Δ
  best : ∀ x ∈ Icc E.lo E.hi, ∀ b ∈ E.bids Δ, U E m β x b ≤ U E m β x (β x)

open Classical in
/-- `F_θ(p)`: probability that all bids are at most `p` -/
noncomputable def F (m : State → ℝ) (β : ℝ → ℝ) (θ : State) (p : ℝ) : ℝ :=
  pexp (m θ) (law E β θ) fun _ y => if ∀ i, y i ≤ p then 1 else 0
open Classical in
/-- `F_θ(p-)`: probability that all bids are below `p` -/
noncomputable def Fleft (m : State → ℝ) (β : ℝ → ℝ) (θ : State) (p : ℝ) : ℝ :=
  pexp (m θ) (law E β θ) fun _ y => if ∀ i, y i < p then 1 else 0
/-- `E[p | θ]`: expected winning bid, given that there is a bidder -/
noncomputable def price (m : State → ℝ) (β : ℝ → ℝ) (θ : State) : ℝ :=
  pexp (m θ) (law E β θ) (fun _ y => top y) / (1 - Real.exp (-m θ))

/-- A sequence of games and equilibria as in Theorem 1, Proposition 2 and Corollary 1: means that tend to infinity,
steps `Δ_k ≥ 0` that tend to 0 (`v_h` on the grid), an equilibrium of each game, and `μ_h/μ_l → r ∈ [0, ∞]`. -/
structure Seq (r : ℝ≥0∞) where
  m : ℕ → State → ℝ
  Δ : ℕ → ℝ
  β : ℕ → ℝ → ℝ
  m_pos : ∀ k θ, 0 < m k θ
  m_top : ∀ θ, Tendsto (fun k => m k θ) atTop atTop
  ratio : Tendsto (fun k => ENNReal.ofReal (m k .h / m k .l)) atTop (𝓝 r)
  Δ_nonneg : ∀ k, 0 ≤ Δ k
  Δ_grid : ∀ k, 0 < Δ k → ∃ j : ℕ, E.vh = E.vl + j * Δ k
  Δ_zero : Tendsto Δ atTop (𝓝 0)
  eq : ∀ k, Equilibrium E (m k) (Δ k) (β k)

/-- formula (5) -/
noncomputable def OmegaL (r p : ℝ) : ℝ :=
  if p ≤ E.vl then 0 else if (E.vl + E.odds * E.gbar * r * E.vh) / (1 + E.odds * E.gbar * r) ≤ p then 1
  else (1 / (E.odds * E.gbar * r) * ((p - E.vl) / (E.vh - p))) ^ (1 / (E.gbar * r - 1))
/-- formulas (5) and (6) -/
noncomputable def Omega (r p : ℝ) : State → ℝ
  | .l => OmegaL E r p
  | .h => OmegaL E r p ^ (E.gbar * r)

/-- Item 1 of Theorem 1 -/
def ItemOne : Prop := ∀ (E : Prim) (r : ℝ≥0∞) (S : Seq E r), 1 < ENNReal.ofReal E.gbar * r →
  (r ≠ ⊤ → ∀ θ p, Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 (Omega E r.toReal p θ))) ∧
  (r = ⊤ → ∀ θ p, (p < E.v θ → Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 0)) ∧
    (E.v θ < p → Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 1)))

/-- Item 2a of Theorem 1 -/
def ItemTwoA : Prop := ∀ (E : Prim) (r : ℝ≥0∞) (S : Seq E r), ENNReal.ofReal E.gbar * r < 1 →
  ∃ b : ℕ → ℝ, (∀ k, b k ∈ E.bids (S.Δ k)) ∧
    (∀ θ, Tendsto (fun k => F E (S.m k) (S.β k) θ (b k + S.Δ k) -
      if S.Δ k = 0 then Fleft E (S.m k) (S.β k) θ (b k) else F E (S.m k) (S.β k) θ (b k - S.Δ k)) atTop (𝓝 1)) ∧
    E.Evtop r ≤ liminf b atTop ∧ limsup b atTop ≤ E.Ev

/-- Item 3 of Theorem 1 -/
def ItemThree : Prop := ∀ (E : Prim) (r : ℝ≥0∞) (S : Seq E r), ENNReal.ofReal E.gbar * r = 1 →
  ∀ θ p, (p < E.Ev → Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 0)) ∧
    (E.Ev < p → Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 1))

/-- Corollary 1. In (i) the limits of the expected price are shown to exist. -/
def CorollaryOne : Prop := ∀ (E : Prim) (r : ℝ≥0∞) (S : Seq E r),
  (1 < ENNReal.ofReal E.gbar * r → ∃ P : State → ℝ,
    (∀ θ, Tendsto (fun k => price E (S.m k) (S.β k) θ) atTop (𝓝 (P θ))) ∧
    P .l < E.Ev ∧ E.Ev < P .h ∧ E.ρ .l * P .l + E.ρ .h * P .h = E.Ev) ∧
  (ENNReal.ofReal E.gbar * r < 1 →
    Tendsto (fun k => price E (S.m k) (S.β k) .h - price E (S.m k) (S.β k) .l) atTop (𝓝 0) ∧
    ∀ θ, limsup (fun k => price E (S.m k) (S.β k) θ) atTop ≤ E.Ev)

/-- **The conjecture of p. 856**: the characterization results with `μ_h/μ_l` in place of `n_h/n_l`. -/
def Conjecture : Prop := ItemOne ∧ ItemTwoA ∧ ItemThree ∧ CorollaryOne

/-! ### Checks -/

/-- The belief of an invited bidder. With `n` bidders in the auction, an invited bidder has the weight `n` (the print:
invited with probability `n/N`) and `n - 1` rivals. For a Poisson number `n` the weights are the mean times a
Poisson number of rivals, as in `post` and `U`. -/
theorem size_biased (η : ℝ) (a : ℕ → ℝ) :
    ∑' n : ℕ, Real.exp (-η) * η ^ (n + 1) / (n + 1).factorial * (n + 1) * a n
      = η * ∑' n : ℕ, Real.exp (-η) * η ^ n / n.factorial * a n := by
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  have h' : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.factorial_succ]; push_cast
  field_simp
  ring

/-- the primitives can be met: `v_h = 1`, `v_l = 0`, prior 1/2, signals on `[0,1]`, `g_h = (1 + x) / 1.5`, `g_l = 1` -/
noncomputable def example1 : Prim where
  ρ := fun _ => 1/2
  ρ_pos := by intro _; norm_num
  ρ_sum := by norm_num
  vh := 1
  vl := 0
  vl_nonneg := le_rfl
  v_lt := one_pos
  lo := 0
  hi := 1
  lo_lt_hi := one_pos
  g := fun θ x => match θ with | .h => (1 + x) / (3/2) | .l => 1
  g_meas := by intro θ; cases θ <;> simp only <;> fun_prop
  g_pos := by
    intro θ x hx; cases θ
    · have := hx.1; dsimp only; positivity
    · exact one_pos
  g_int := by
    intro θ; rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    cases θ
    · dsimp only
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add (by simp) (by simp)]; simp; norm_num
    · simp
  mlrp := by intro x _ y _ h; dsimp only; gcongr
  right_cont := by intro x _; dsimp only; exact (by fun_prop : Continuous fun x : ℝ => (1 + x) / (3/2) / 1).continuousWithinAt
  top_cont := by dsimp only; exact (by fun_prop : Continuous fun x : ℝ => (1 + x) / (3/2) / 1).continuousWithinAt
  low_lt := by norm_num
  lt_high := by norm_num

/-- the four cases of the payoff, two shown: alone, the bid is paid; one rival at the same bid, half -/
theorem payoff_alone (v b : ℝ) (y : Fin 0 → ℝ) : payoff v b 0 y = v - b := by simp [payoff, ties]
theorem payoff_tie (v b : ℝ) : payoff v b 1 (fun _ => b) = (v - b) / 2 := by simp [payoff, ties]; norm_num
theorem payoff_loser (v b : ℝ) {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (h : b < y i) : payoff v b n y = 0 :=
  if_pos ⟨i, h⟩

end LW

#print axioms LW.size_biased
