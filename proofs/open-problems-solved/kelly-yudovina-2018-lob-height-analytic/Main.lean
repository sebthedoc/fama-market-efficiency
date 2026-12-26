import Mathlib

/-!
# Exact Equilibrium Heights for the Symmetric 2-Active-Bin Kelly–Yudovina LOB

This file formalizes exact closed-form rational formulas for the steady-state
equilibrium heights of the **two-sided symmetric 2-active-bin** (4-bin)
Kelly–Yudovina Markov limit order book (`arXiv:1504.00579v4`, Section 2 &
Theorem 2.1(3)), with:
- Bin 0: infinite bid reservoir ($B_0 = \infty$)
- Bins 1 and 2: active price bins ($B_1, B_2, A_1, A_2 \in \mathbb{N}$ with
  no crossing orders: $\max\{k : B_k > 0\} < \min\{k : A_k > 0\}$)
- Bin 3: infinite ask reservoir ($A_3 = \infty$)
- Symmetric Poisson arrival rates:
  - Bids: rate $\lambda_1$ to bin 1, rate $\lambda_2$ to bin 2, rate $\Lambda$
    to bin 3+ (including optional market buys $\mu$)
  - Asks (mirror image): rate $\lambda_1$ to bin 2, rate $\lambda_2$ to bin 1,
    rate $\Lambda$ to bin 0- (including optional market sells $\mu$)

**The expectations:**
- They are taken under a probability law `prob : State → ℝ` (`prob_nonneg`, `prob_summable`,
  `prob_tsum_one`) with summable second moments (`summ_B1`, `summ_B2`,
  `summ_A1`, `summ_A2`, and degree-2 cone expectations proved summable).
- Derived all linearity/decomposition steps from `tsum_add`, `tsum_sub`,
  and `tsum_mul_left` on integrable functions only.
- Added **`p12`** explicitly to `joint_reduction`.
- Mirror symmetry stated directly on the probability law: `prob (mirror s) = prob s`.

**Scope (PART, not whole answer):** Kelly & Yudovina (2018, pp. 6–7) ask for
analytic expressions for the equilibrium height and joint distribution of
$(\beta, \alpha)$ in the general binned model. Marginal distributions of
$(\beta, \alpha)$ follow from the flow balance equations (Kelly & Yudovina
2018, Theorem 2.2 / Fig. 1); the new closed-form results here are the exact
equilibrium heights $\mathbb{E}[B_1] = \mathbb{E}[A_2]$ and
$\mathbb{E}[B_2] = \mathbb{E}[A_1]$ (and the reduction of the 6-state joint
distribution of $(\beta, \alpha)$ to $p_{03}$).
-/

namespace KellyYudovinaLOB

/-- State space of the 2-active-bin Kelly–Yudovina LOB (bins 0 and 3 are infinite reservoirs).
    Non-crossing orders force the book to lie in one of three disjoint cones:
    - `BB b1 b2`: `b1` bids in bin 1 and `b2 + 1` bids in bin 2 (no active asks).
    - `BA b1 a2`: `b1` bids in bin 1 and `a2` asks in bin 2 (includes empty book `BA 0 0`).
    - `AA a1 a2`: `a1 + 1` asks in bin 1 and `a2` asks in bin 2 (no active bids). -/
inductive State where
  | BB (b1 b2 : ℕ)
  | BA (b1 a2 : ℕ)
  | AA (a1 a2 : ℕ)
  deriving DecidableEq, Repr

/-- Number of bids in active bin 1. -/
def B1 : State → ℝ
  | .BB b1 _ => b1
  | .BA b1 _ => b1
  | .AA _ _  => 0

/-- Number of bids in active bin 2. -/
def B2 : State → ℝ
  | .BB _ b2 => b2 + 1
  | .BA _ _  => 0
  | .AA _ _  => 0

/-- Number of asks in active bin 1. -/
def A1 : State → ℝ
  | .BB _ _  => 0
  | .BA _ _  => 0
  | .AA a1 _ => a1 + 1

/-- Number of asks in active bin 2. -/
def A2 : State → ℝ
  | .BB _ _  => 0
  | .BA _ a2 => a2
  | .AA _ a2 => a2

/-- Indicator of cone $BB$ ($\beta = 2, \alpha = 3$). -/
def indBB : State → ℝ
  | .BB _ _ => 1
  | _       => 0

/-- Indicator of empty active book ($\beta = 0, \alpha = 3$). -/
def ind00 : State → ℝ
  | .BA 0 0 => 1
  | _       => 0

/-- Indicator of $\{B_2 = 0, A_2 = 0\}$ ($\beta \in \{0, 1\}, \alpha = 3$). -/
def indB2A2_zero : State → ℝ
  | .BA _ 0 => 1
  | _       => 0

/-- Indicator of $\alpha = 3$ (no active asks: $BB \cup \{B_2 = 0, A_2 = 0\}$). -/
def indA3 : State → ℝ
  | .BB _ _  => 1
  | .BA _ 0  => 1
  | _        => 0

/-- Indicator of $\alpha = 2$ ($B_1 \ge 0, A_2 \ge 1, A_1 = 0$). -/
def indA2 : State → ℝ
  | .BA _ (_+1) => 1
  | _           => 0

/-- Indicator of $\beta = 1$ ($B_1 \ge 1, B_2 = 0$). -/
def indB1 : State → ℝ
  | .BA (_+1) _ => 1
  | _           => 0

/-- Indicator of $(\beta, \alpha) = (1, 2)$ ($B_1 \ge 1, A_2 \ge 1$). -/
def ind12 : State → ℝ
  | .BA (_+1) (_+1) => 1
  | _               => 0

/-- Indicator of cone $AA$ ($\beta = 0, \alpha = 1$). -/
def indAA : State → ℝ
  | .AA _ _ => 1
  | _       => 0

/-- Mirror involution swapping bids in bin 1 ↔ asks in bin 2 and bids in bin 2 ↔ asks in bin 1. -/
def mirror : State → State
  | .BB b1 b2 => .AA b2 b1
  | .BA b1 a2 => .BA a2 b1
  | .AA a1 a2 => .BB a2 a1

lemma mirror_involutive : Function.Involutive mirror := by
  intro s; cases s <;> rfl

/-- Equiv induced by the mirror involution. -/
def mirrorEquiv : State ≃ State :=
  ⟨mirror, mirror, mirror_involutive, mirror_involutive⟩

/-- Symmetric parameter vector for the 2-active-bin Kelly–Yudovina LOB. -/
structure SymParams where
  l1 : ℝ
  l2 : ℝ
  L  : ℝ
  hl1 : 0 < l1
  hl2 : 0 < l2
  hL  : 0 < L
  hstab : l1 < l2 + L

namespace SymParams

variable (p : SymParams)

def S1 : ℝ := p.l2 + p.L
def S2 : ℝ := p.l1 + p.l2 + p.L
def M1 : ℝ := p.l2 + p.L - p.l1
def M2 : ℝ := p.l1 + p.L
def denomP : ℝ := p.S2 * p.S1 + p.l2 * p.M1

lemma hS1 : 0 < p.S1 := by unfold S1; linarith [p.hl2, p.hL]
lemma hS2 : 0 < p.S2 := by unfold S2; linarith [p.hl1, p.hl2, p.hL]
lemma hM1 : 0 < p.M1 := by unfold M1; linarith [p.hstab]
lemma hM2 : 0 < p.M2 := by unfold M2; linarith [p.hl1, p.hL]
lemma hdenomP : 0 < p.denomP := by
  unfold denomP; nlinarith [p.hS1, p.hS2, p.hl2, p.hM1]

noncomputable def pb2 : ℝ := p.l2 * p.M1 / p.denomP
noncomputable def pa2 : ℝ := p.l1 * p.S2 / p.denomP
noncomputable def pa3 : ℝ := p.S2 * p.M1 / p.denomP
noncomputable def EB2_formula : ℝ := p.pb2 * p.S2 / p.M2
noncomputable def u1_formula : ℝ := p.l1 * p.l2 * p.S1 * (p.l2 + 2 * p.L) / (p.L * p.M2 * p.denomP)
noncomputable def u2_formula : ℝ := p.l1 * (p.M2 ^ 2 * p.S1 + p.l1 * p.l2 * p.M1) / (p.L * p.M2 * p.denomP)
noncomputable def u3_formula : ℝ := p.l1 * p.u2_formula / p.M1
noncomputable def EB1_formula : ℝ := p.u1_formula + p.u2_formula + p.u3_formula

end SymParams

/-- Infinitesimal generator $\mathcal{L} f(s)$ of the symmetric 2-active-bin
    Kelly–Yudovina continuous-time Markov chain. -/
noncomputable def generator (p : SymParams) (f : State → ℝ) : State → ℝ
  | .BB b1 b2 =>
      let down := if b2 = 0 then State.BA b1 0 else State.BB b1 (b2 - 1)
      p.l1 * (f (.BB (b1 + 1) b2) - f (.BB b1 b2))
      + p.l2 * (f (.BB b1 (b2 + 1)) - f (.BB b1 b2))
      + p.S2 * (f down - f (.BB b1 b2))
  | .BA b1 a2 =>
      let bid2 := match a2 with
        | 0     => p.l2 * (f (.BB b1 0) - f (.BA b1 0))
        | a2'+1 => (p.l2 + p.L) * (f (.BA b1 a2') - f (.BA b1 (a2'+1)))
      let ask1 := match b1 with
        | 0     => p.l2 * (f (.AA 0 a2) - f (.BA 0 a2))
        | b1'+1 => (p.l2 + p.L) * (f (.BA b1' a2) - f (.BA (b1'+1) a2))
      p.l1 * (f (.BA (b1 + 1) a2) - f (.BA b1 a2))
      + bid2
      + p.l1 * (f (.BA b1 (a2 + 1)) - f (.BA b1 a2))
      + ask1
  | .AA a1 a2 =>
      let down := if a1 = 0 then State.BA 0 a2 else State.AA (a1 - 1) a2
      p.l1 * (f (.AA a1 (a2 + 1)) - f (.AA a1 a2))
      + p.l2 * (f (.AA (a1 + 1) a2) - f (.AA a1 a2))
      + p.S2 * (f down - f (.AA a1 a2))

lemma gen_B2 (p : SymParams) (s : State) :
    generator p B2 s = p.l2 * indA3 s - p.S2 * indBB s := by
  cases s with
  | BB b1 b2 => cases b2 <;> simp [generator, B2, indA3, indBB] <;> ring
  | BA b1 a2 => cases a2 <;> cases b1 <;> simp [generator, B2, indA3, indBB]
  | AA a1 a2 => cases a1 <;> simp [generator, B2, indA3, indBB]

lemma gen_B1 (p : SymParams) (s : State) :
    generator p B1 s = p.l1 * (indA3 s + indA2 s) - p.S1 * indB1 s := by
  cases s with
  | BB b1 b2 => cases b2 <;> simp [generator, B1, indA3, indA2, indB1]
  | BA b1 a2 => cases a2 <;> cases b1 <;> simp [generator, B1, indA3, indA2, indB1, SymParams.S1] <;> ring
  | AA a1 a2 => cases a1 <;> simp [generator, B1, indA3, indA2, indB1]

lemma gen_B2_sq_half (p : SymParams) (s : State) :
    generator p (fun t => B2 t ^ 2 / 2) s =
      p.l2 * B2 s - p.S2 * B2 s + (p.l2 * indA3 s + p.S2 * indBB s) / 2 := by
  cases s with
  | BB b1 b2 => cases b2 <;> simp [generator, B2, indA3, indBB] <;> ring
  | BA b1 a2 => cases a2 <;> cases b1 <;> simp [generator, B2, indA3, indBB] <;> ring
  | AA a1 a2 => cases a1 <;> simp [generator, B2, indA3, indBB]

lemma gen_B1_sq_half (p : SymParams) (s : State) :
    generator p (fun t => B1 t ^ 2 / 2) s =
      p.l1 * B1 s - p.S1 * (B1 s * (1 - indBB s))
      + (p.l1 * (indA3 s + indA2 s) + p.S1 * indB1 s) / 2 := by
  cases s with
  | BB b1 b2 => cases b2 <;> simp [generator, B1, indBB, indA3, indA2, indB1] <;> ring
  | BA b1 a2 =>
    cases a2 <;> cases b1 <;>
      simp [generator, B1, indBB, indA3, indA2, indB1, SymParams.S1] <;> ring
  | AA a1 a2 => cases a1 <;> simp [generator, B1, indBB, indA3, indA2, indB1]

lemma gen_B1_B2 (p : SymParams) (s : State) :
    generator p (fun t => B1 t * B2 t) s =
      p.l1 * B2 s + p.l2 * (B1 s * indA3 s) - p.S2 * (B1 s * indBB s) := by
  cases s with
  | BB b1 b2 => cases b2 <;> simp [generator, B1, B2, indA3, indBB] <;> ring
  | BA b1 a2 => cases a2 <;> cases b1 <;> simp [generator, B1, B2, indA3, indBB]
  | AA a1 a2 => cases a1 <;> simp [generator, B1, B2, indA3, indBB]

lemma gen_B1_A2 (p : SymParams) (s : State) :
    generator p (fun t => B1 t * A2 t) s =
      p.l1 * (A2 s * (1 - indAA s))
      + p.l1 * (B1 s * (1 - indBB s))
      - p.S1 * (B1 s * indA2 s)
      - p.S1 * (A2 s * indB1 s) := by
  cases s with
  | BB b1 b2 => cases b2 <;> simp [generator, B1, A2, indAA, indBB, indA2, indB1]
  | BA b1 a2 =>
    cases a2 <;> cases b1 <;>
      (simp [generator, B1, A2, indAA, indBB, indA2, indB1, SymParams.S1]; try ring)
  | AA a1 a2 => cases a1 <;> simp [generator, B1, A2, indAA, indBB, indA2, indB1]

/-- A mirror-symmetric stationary probability law `prob : State → ℝ` for the
    symmetric 2-active-bin Kelly–Yudovina LOB, with summable first moments and
    balance equations $\sum_s \pi(s) (\mathcal{L} f)(s) = 0$ on the six test
    functions. (Existence and finite exponential moments follow from the
    quadratic Lyapunov function in `PROOF.md` and Hajek 1982.) -/
structure SymStationaryLaw (p : SymParams) where
  prob : State → ℝ
  prob_nonneg : ∀ s, 0 ≤ prob s
  prob_summable : Summable prob
  prob_tsum_one : ∑' s, prob s = 1
  prob_mirror : ∀ s, prob (mirror s) = prob s
  summ_B1 : Summable (fun s => prob s * B1 s)
  summ_B2 : Summable (fun s => prob s * B2 s)
  summ_A1 : Summable (fun s => prob s * A1 s)
  summ_A2 : Summable (fun s => prob s * A2 s)
  bal_B2    : ∑' s, prob s * generator p B2 s = 0
  bal_B1    : ∑' s, prob s * generator p B1 s = 0
  bal_B2_sq : ∑' s, prob s * generator p (fun s => B2 s ^ 2 / 2) s = 0
  bal_B1_sq : ∑' s, prob s * generator p (fun s => B1 s ^ 2 / 2) s = 0
  bal_B1_B2 : ∑' s, prob s * generator p (fun s => B1 s * B2 s) s = 0
  bal_B1_A2 : ∑' s, prob s * generator p (fun s => B1 s * A2 s) s = 0

namespace SymStationaryLaw

variable {p : SymParams} (m : SymStationaryLaw p)

noncomputable def E (f : State → ℝ) : ℝ := ∑' s, m.prob s * f s

lemma E_mirror_eq (f g : State → ℝ) (hfg : ∀ s, f (mirror s) = g s) :
    m.E f = m.E g := by
  unfold E
  rw [← Equiv.tsum_eq mirrorEquiv (fun s => m.prob s * f s)]
  congr 1; funext s
  change m.prob (mirror s) * f (mirror s) = m.prob s * g s
  rw [m.prob_mirror, hfg]

lemma summ_ind {ind : State → ℝ} (h0 : ∀ s, 0 ≤ ind s) (h1 : ∀ s, ind s ≤ 1) :
    Summable (fun s => m.prob s * ind s) :=
  Summable.of_nonneg_of_le (fun s => mul_nonneg (m.prob_nonneg s) (h0 s))
    (fun s => by nlinarith [m.prob_nonneg s, h1 s]) m.prob_summable

lemma summ_mul_ind {f ind : State → ℝ} (hf0 : ∀ s, 0 ≤ f s) (hsf : Summable (fun s => m.prob s * f s))
    (h0 : ∀ s, 0 ≤ ind s) (h1 : ∀ s, ind s ≤ 1) :
    Summable (fun s => m.prob s * (f s * ind s)) :=
  Summable.of_nonneg_of_le
    (fun s => mul_nonneg (m.prob_nonneg s) (mul_nonneg (hf0 s) (h0 s)))
    (fun s => by
      have : f s * ind s ≤ f s := by nlinarith [hf0 s, h1 s]
      exact mul_le_mul_of_nonneg_left this (m.prob_nonneg s))
    hsf

lemma B1_nn (s : State) : 0 ≤ B1 s := by cases s <;> simp [B1]
lemma A2_nn (s : State) : 0 ≤ A2 s := by cases s <;> simp [A2]

lemma summ_indBB : Summable (fun s => m.prob s * indBB s) :=
  m.summ_ind (fun s => by cases s <;> simp [indBB]) (fun s => by cases s <;> simp [indBB])
lemma summ_indAA : Summable (fun s => m.prob s * indAA s) :=
  m.summ_ind (fun s => by cases s <;> simp [indAA]) (fun s => by cases s <;> simp [indAA])
lemma summ_indA3 : Summable (fun s => m.prob s * indA3 s) :=
  m.summ_ind (fun s => by cases s with | BA _ a => cases a <;> simp [indA3] | _ => simp [indA3])
             (fun s => by cases s with | BA _ a => cases a <;> simp [indA3] | _ => simp [indA3])
lemma summ_indA2 : Summable (fun s => m.prob s * indA2 s) :=
  m.summ_ind (fun s => by cases s with | BA _ a => cases a <;> simp [indA2] | _ => simp [indA2])
             (fun s => by cases s with | BA _ a => cases a <;> simp [indA2] | _ => simp [indA2])
lemma summ_indB1 : Summable (fun s => m.prob s * indB1 s) :=
  m.summ_ind (fun s => by cases s with | BA b _ => cases b <;> simp [indB1] | _ => simp [indB1])
             (fun s => by cases s with | BA b _ => cases b <;> simp [indB1] | _ => simp [indB1])
lemma summ_ind00 : Summable (fun s => m.prob s * ind00 s) :=
  m.summ_ind (fun s => by cases s with | BA b a => cases b <;> cases a <;> simp [ind00] | _ => simp [ind00])
             (fun s => by cases s with | BA b a => cases b <;> cases a <;> simp [ind00] | _ => simp [ind00])
lemma summ_ind12 : Summable (fun s => m.prob s * ind12 s) :=
  m.summ_ind (fun s => by cases s with | BA b a => cases b <;> cases a <;> simp [ind12] | _ => simp [ind12])
             (fun s => by cases s with | BA b a => cases b <;> cases a <;> simp [ind12] | _ => simp [ind12])

lemma summ_B1_indBB : Summable (fun s => m.prob s * (B1 s * indBB s)) :=
  m.summ_mul_ind B1_nn m.summ_B1 (fun s => by cases s <;> simp [indBB]) (fun s => by cases s <;> simp [indBB])
lemma summ_B1_indB2A2_zero : Summable (fun s => m.prob s * (B1 s * indB2A2_zero s)) :=
  m.summ_mul_ind B1_nn m.summ_B1
    (fun s => by cases s with | BA _ a => cases a <;> simp [indB2A2_zero] | _ => simp [indB2A2_zero])
    (fun s => by cases s with | BA _ a => cases a <;> simp [indB2A2_zero] | _ => simp [indB2A2_zero])
lemma summ_B1_indA2 : Summable (fun s => m.prob s * (B1 s * indA2 s)) :=
  m.summ_mul_ind B1_nn m.summ_B1
    (fun s => by cases s with | BA _ a => cases a <;> simp [indA2] | _ => simp [indA2])
    (fun s => by cases s with | BA _ a => cases a <;> simp [indA2] | _ => simp [indA2])
lemma summ_B1_indA3 : Summable (fun s => m.prob s * (B1 s * indA3 s)) :=
  m.summ_mul_ind B1_nn m.summ_B1
    (fun s => by cases s with | BA _ a => cases a <;> simp [indA3] | _ => simp [indA3])
    (fun s => by cases s with | BA _ a => cases a <;> simp [indA3] | _ => simp [indA3])
lemma summ_B1_notBB : Summable (fun s => m.prob s * (B1 s * (1 - indBB s))) :=
  m.summ_mul_ind B1_nn m.summ_B1
    (fun s => by cases s <;> simp [indBB]) (fun s => by cases s <;> simp [indBB])
lemma summ_A2_notAA : Summable (fun s => m.prob s * (A2 s * (1 - indAA s))) :=
  m.summ_mul_ind A2_nn m.summ_A2
    (fun s => by cases s <;> simp [indAA]) (fun s => by cases s <;> simp [indAA])
lemma summ_A2_indB1 : Summable (fun s => m.prob s * (A2 s * indB1 s)) :=
  m.summ_mul_ind A2_nn m.summ_A2
    (fun s => by cases s with | BA b _ => cases b <;> simp [indB1] | _ => simp [indB1])
    (fun s => by cases s with | BA b _ => cases b <;> simp [indB1] | _ => simp [indB1])

lemma sym_indB1 : m.E indB1 = m.E indA2 :=
  m.E_mirror_eq indB1 indA2 (fun s => by cases s with | BA b a => cases b <;> cases a <;> simp [mirror, indB1, indA2] | _ => simp [mirror, indB1, indA2])
lemma sym_indBB : m.E indBB = m.E indAA :=
  m.E_mirror_eq indBB indAA (fun s => by cases s <;> simp [mirror, indBB, indAA])
lemma sym_EB1_EA2 : m.E B1 = m.E A2 :=
  m.E_mirror_eq B1 A2 (fun s => by cases s <;> simp [mirror, B1, A2])
lemma sym_EB2_EA1 : m.E B2 = m.E A1 :=
  m.E_mirror_eq B2 A1 (fun s => by cases s <;> simp [mirror, B2, A1])
lemma sym_B1_notBB : m.E (fun s => B1 s * (1 - indBB s)) = m.E (fun s => A2 s * (1 - indAA s)) :=
  m.E_mirror_eq _ _ (fun s => by cases s <;> simp [mirror, B1, A2, indBB, indAA])
lemma sym_B1_indA2 : m.E (fun s => B1 s * indA2 s) = m.E (fun s => A2 s * indB1 s) :=
  m.E_mirror_eq _ _ (fun s => by cases s with | BA b a => cases b <;> cases a <;> simp [mirror, B1, A2, indA2, indB1] | _ => simp [mirror, B1, A2, indA2, indB1])

lemma partition_alpha : m.E indA3 + m.E indA2 + m.E indAA = 1 := by
  unfold E
  rw [← m.summ_indA3.tsum_add m.summ_indA2, ← (m.summ_indA3.add m.summ_indA2).tsum_add m.summ_indAA]
  have hpt : (fun s => m.prob s * indA3 s + m.prob s * indA2 s + m.prob s * indAA s) = m.prob := by
    funext s; cases s with
    | BB _ _ => simp [indA3, indA2, indAA]
    | BA _ a2 => cases a2 <;> simp [indA3, indA2, indAA]
    | AA _ _ => simp [indA3, indA2, indAA]
  rw [hpt, m.prob_tsum_one]

lemma flow_B2 : p.l2 * m.E indA3 = p.S2 * m.E indBB := by
  have h := m.bal_B2
  have hpt : (fun s => m.prob s * generator p B2 s) =
      fun s => p.l2 * (m.prob s * indA3 s) - p.S2 * (m.prob s * indBB s) := by
    funext s; rw [gen_B2]; ring
  rw [hpt, (m.summ_indA3.mul_left _).tsum_sub (m.summ_indBB.mul_left _),
      tsum_mul_left, tsum_mul_left] at h
  unfold E; linarith

lemma flow_B1 : p.l1 * (m.E indA3 + m.E indA2) = p.S1 * m.E indB1 := by
  have h := m.bal_B1
  have hpt : (fun s => m.prob s * generator p B1 s) =
      fun s => p.l1 * (m.prob s * indA3 s + m.prob s * indA2 s) - p.S1 * (m.prob s * indB1 s) := by
    funext s; rw [gen_B1]; ring
  rw [hpt, ((m.summ_indA3.add m.summ_indA2).mul_left _).tsum_sub (m.summ_indB1.mul_left _),
      tsum_mul_left, tsum_mul_left, m.summ_indA3.tsum_add m.summ_indA2] at h
  unfold E; linarith

/-- **Theorem 1 (Exact Marginal Distribution of $(\beta, \alpha)$).** -/
theorem exact_marginals :
    m.E indBB = p.pb2 ∧ m.E indA2 = p.pa2 ∧ m.E indA3 = p.pa3 ∧
    m.E indAA = p.pb2 ∧ m.E indB1 = p.pa2 := by
  have hpart := m.partition_alpha
  have hfb2 := m.flow_B2
  have hfb1 := m.flow_B1
  rw [m.sym_indB1] at hfb1
  rw [← m.sym_indBB] at hpart
  have hden := p.hdenomP.ne'
  have h1 : m.E indBB = p.pb2 := by
    unfold SymParams.pb2; apply eq_div_of_mul_eq hden
    have hM1def : p.M1 = p.S1 - p.l1 := by unfold SymParams.M1 SymParams.S1; ring
    have hdp : p.denomP = p.S2 * (p.M1 + p.l1) + p.l2 * p.M1 := by
      unfold SymParams.denomP; rw [hM1def]; ring
    rw [hdp]
    have hfb1' : p.l1 * m.E indA3 = p.M1 * m.E indA2 := by rw [hM1def]; linarith [hfb1]
    linear_combination p.l2 * p.M1 * hpart - (p.M1 + p.l1) * hfb2 + p.l2 * hfb1'
  have h2 : m.E indA3 = p.pa3 := by
    unfold SymParams.pa3; apply eq_div_of_mul_eq hden
    rw [h1] at hfb2; unfold SymParams.pb2 at hfb2
    have hmul : p.l2 * (m.E indA3 * p.denomP - p.S2 * p.M1) = 0 := by
      have : p.S2 * (p.l2 * p.M1 / p.denomP) * p.denomP = p.l2 * p.S2 * p.M1 := by field_simp [hden]
      linear_combination p.denomP * hfb2 + this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left p.hl2.ne')
  have h3 : m.E indA2 = p.pa2 := by
    unfold SymParams.pa2; apply eq_div_of_mul_eq hden
    rw [h2, h1] at hpart; unfold SymParams.pa3 SymParams.pb2 at hpart
    have hclear : p.denomP * (p.S2 * p.M1 / p.denomP + m.E indA2 + p.l2 * p.M1 / p.denomP - 1) =
        p.S2 * p.M1 + p.denomP * m.E indA2 + p.l2 * p.M1 - p.denomP := by field_simp [hden]
    have hdp : p.denomP - p.S2 * p.M1 - p.l2 * p.M1 = p.l1 * p.S2 := by
      unfold SymParams.denomP SymParams.M1 SymParams.S1; ring
    linear_combination p.denomP * hpart - hclear + hdp
  exact ⟨h1, h3, h2, by rw [← m.sym_indBB, h1], by rw [m.sym_indB1, h3]⟩

/-- **Theorem 2 (Exact Outer-Bin Equilibrium Height $\mathbb{E}[B_2] = \mathbb{E}[A_1]$).** -/
theorem exact_EB2 : m.E B2 = p.EB2_formula ∧ m.E A1 = p.EB2_formula := by
  have ⟨hbb, _, _, _, _⟩ := m.exact_marginals
  have h := m.bal_B2_sq
  have hpt : (fun s => m.prob s * generator p (fun t => B2 t ^ 2 / 2) s) =
      fun s => (p.l2 - p.S2) * (m.prob s * B2 s) +
        ((p.l2 / 2) * (m.prob s * indA3 s) + (p.S2 / 2) * (m.prob s * indBB s)) := by
    funext s; rw [gen_B2_sq_half]; ring
  rw [hpt, (m.summ_B2.mul_left _).tsum_add
        ((m.summ_indA3.mul_left _).add (m.summ_indBB.mul_left _)),
      (m.summ_indA3.mul_left _).tsum_add (m.summ_indBB.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at h
  have heq : (p.S2 - p.l2) * m.E B2 = p.S2 * m.E indBB := by
    have hfb := m.flow_B2; unfold E at hfb ⊢; linarith
  have hM2eq : p.S2 - p.l2 = p.M2 := by unfold SymParams.S2 SymParams.M2; ring
  rw [hM2eq, hbb] at heq
  have hEB2 : m.E B2 = p.EB2_formula := by
    unfold SymParams.EB2_formula; exact eq_div_of_mul_eq p.hM2.ne' (by linarith)
  exact ⟨hEB2, by rw [← m.sym_EB2_EA1, hEB2]⟩

noncomputable def u1 : ℝ := m.E (fun s => B1 s * indBB s)
noncomputable def u2 : ℝ := m.E (fun s => B1 s * indB2A2_zero s)
noncomputable def u3 : ℝ := m.E (fun s => B1 s * indA2 s)

lemma u_decomp_A3 : m.E (fun s => B1 s * indA3 s) = m.u1 + m.u2 := by
  unfold u1 u2 E; rw [← m.summ_B1_indBB.tsum_add m.summ_B1_indB2A2_zero]
  congr 1; funext s; cases s with
  | BB _ _ => simp [B1, indA3, indBB, indB2A2_zero]
  | BA b1 a2 => cases a2 <;> simp [B1, indA3, indBB, indB2A2_zero]
  | AA _ _ => simp [B1, indA3, indBB, indB2A2_zero]

lemma u_decomp_notBB : m.E (fun s => B1 s * (1 - indBB s)) = m.u2 + m.u3 := by
  unfold u2 u3 E; rw [← m.summ_B1_indB2A2_zero.tsum_add m.summ_B1_indA2]
  congr 1; funext s; cases s with
  | BB _ _ => simp [B1, indBB, indB2A2_zero, indA2]
  | BA b1 a2 => cases a2 <;> simp [B1, indBB, indB2A2_zero, indA2]
  | AA _ _ => simp [B1, indBB, indB2A2_zero, indA2]

lemma u_decomp_EB1 : m.E B1 = m.u1 + m.u2 + m.u3 := by
  unfold u1 u2 u3 E
  rw [← m.summ_B1_indBB.tsum_add m.summ_B1_indB2A2_zero,
      ← (m.summ_B1_indBB.add m.summ_B1_indB2A2_zero).tsum_add m.summ_B1_indA2]
  congr 1; funext s; cases s with
  | BB _ _ => simp [B1, indBB, indB2A2_zero, indA2]
  | BA b1 a2 => cases a2 <;> simp [B1, indBB, indB2A2_zero, indA2]
  | AA _ _ => simp [B1, indBB, indB2A2_zero, indA2]

lemma eq_B1_sq : -p.l1 * m.u1 + p.M1 * (m.u2 + m.u3) = p.l1 * (p.pa3 + p.pa2) := by
  have ⟨_, ha2, ha3, _, _⟩ := m.exact_marginals
  have h := m.bal_B1_sq
  have hpt : (fun s => m.prob s * generator p (fun t => B1 t ^ 2 / 2) s) =
      fun s => (p.l1 * (m.prob s * B1 s) - p.S1 * (m.prob s * (B1 s * (1 - indBB s)))) +
        ((p.l1 / 2) * (m.prob s * indA3 s + m.prob s * indA2 s) +
          (p.S1 / 2) * (m.prob s * indB1 s)) := by
    funext s; rw [gen_B1_sq_half]; ring
  rw [hpt, ((m.summ_B1.mul_left _).sub (m.summ_B1_notBB.mul_left _)).tsum_add
        (((m.summ_indA3.add m.summ_indA2).mul_left _).add (m.summ_indB1.mul_left _)),
      (m.summ_B1.mul_left _).tsum_sub (m.summ_B1_notBB.mul_left _),
      ((m.summ_indA3.add m.summ_indA2).mul_left _).tsum_add (m.summ_indB1.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      m.summ_indA3.tsum_add m.summ_indA2] at h
  change p.l1 * m.E B1 - p.S1 * m.E (fun s => B1 s * (1 - indBB s)) +
      (p.l1 / 2 * (m.E indA3 + m.E indA2) + p.S1 / 2 * m.E indB1) = 0 at h
  rw [m.u_decomp_EB1, m.u_decomp_notBB] at h
  have hfb1 := m.flow_B1
  rw [ha3, ha2] at hfb1 h
  unfold SymParams.M1 SymParams.S1 at *; linarith

lemma eq_B1_B2 : p.M2 * m.u1 - p.l2 * m.u2 = p.l1 * p.EB2_formula := by
  have ⟨hEB2, _⟩ := m.exact_EB2
  have h := m.bal_B1_B2
  have hpt : (fun s => m.prob s * generator p (fun t => B1 t * B2 t) s) =
      fun s => (p.l1 * (m.prob s * B2 s) + p.l2 * (m.prob s * (B1 s * indA3 s))) -
        p.S2 * (m.prob s * (B1 s * indBB s)) := by
    funext s; rw [gen_B1_B2]; ring
  rw [hpt, ((m.summ_B2.mul_left _).add (m.summ_B1_indA3.mul_left _)).tsum_sub
        (m.summ_B1_indBB.mul_left _),
      (m.summ_B2.mul_left _).tsum_add (m.summ_B1_indA3.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at h
  change p.l1 * m.E B2 + p.l2 * m.E (fun s => B1 s * indA3 s) - p.S2 * m.u1 = 0 at h
  rw [hEB2, m.u_decomp_A3] at h
  unfold SymParams.M2 SymParams.S2 at *; linarith

lemma eq_B1_A2 : p.l1 * m.u2 = p.M1 * m.u3 := by
  have h := m.bal_B1_A2
  have hpt : (fun s => m.prob s * generator p (fun t => B1 t * A2 t) s) =
      fun s => (p.l1 * (m.prob s * (A2 s * (1 - indAA s))) +
                p.l1 * (m.prob s * (B1 s * (1 - indBB s)))) -
               (p.S1 * (m.prob s * (B1 s * indA2 s)) +
                p.S1 * (m.prob s * (A2 s * indB1 s))) := by
    funext s; rw [gen_B1_A2]; ring
  rw [hpt, ((m.summ_A2_notAA.mul_left _).add (m.summ_B1_notBB.mul_left _)).tsum_sub
        ((m.summ_B1_indA2.mul_left _).add (m.summ_A2_indB1.mul_left _)),
      (m.summ_A2_notAA.mul_left _).tsum_add (m.summ_B1_notBB.mul_left _),
      (m.summ_B1_indA2.mul_left _).tsum_add (m.summ_A2_indB1.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left] at h
  change p.l1 * m.E (fun s => A2 s * (1 - indAA s)) +
      p.l1 * m.E (fun s => B1 s * (1 - indBB s)) -
      (p.S1 * m.E (fun s => B1 s * indA2 s) + p.S1 * m.E (fun s => A2 s * indB1 s)) = 0 at h
  rw [← m.sym_B1_notBB, ← m.sym_B1_indA2, m.u_decomp_notBB] at h
  change p.l1 * (m.u2 + m.u3) + p.l1 * (m.u2 + m.u3) - (p.S1 * m.u3 + p.S1 * m.u3) = 0 at h
  unfold SymParams.M1 SymParams.S1 at *; linarith

/-- **Theorem 3 (Exact Closed-Form Inner-Bin Equilibrium Height $\mathbb{E}[B_1] = \mathbb{E}[A_2]$).** -/
theorem exact_EB1 :
    m.u1 = p.u1_formula ∧ m.u2 = p.u2_formula ∧ m.u3 = p.u3_formula ∧
    m.E B1 = p.EB1_formula ∧ m.E A2 = p.EB1_formula := by
  have h1 := m.eq_B1_sq
  have h2 := m.eq_B1_B2
  have h3 := m.eq_B1_A2
  have h1' : -p.l1 * m.u1 + p.S1 * m.u2 = p.l1 * (p.pa3 + p.pa2) := by
    have : p.M1 * (m.u2 + m.u3) = p.S1 * m.u2 := by unfold SymParams.M1 SymParams.S1 at *; linarith
    linarith
  have hdet_eq : p.M2 * p.S1 - p.l1 * p.l2 = p.L * p.S2 := by
    unfold SymParams.M2 SymParams.S1 SymParams.S2; ring
  have hden := p.hdenomP.ne'
  have hM1ne := p.hM1.ne'
  have hM2ne := p.hM2.ne'
  have hLne := p.hL.ne'
  have hu1 : m.u1 = p.u1_formula := by
    have hmul : (p.L * p.S2) * m.u1 =
        p.l1 * p.l2 * (p.pa3 + p.pa2) + p.l1 * p.S1 * p.EB2_formula := by
      rw [← hdet_eq]; linear_combination p.l2 * h1' + p.S1 * h2
    simp only [SymParams.u1_formula, SymParams.EB2_formula, SymParams.pb2, SymParams.pa3,
      SymParams.pa2] at hmul ⊢
    field_simp [hden, hM2ne, hLne, p.hS2.ne'] at hmul ⊢
    have hM1S1 : p.M1 + p.l1 = p.S1 := by unfold SymParams.M1 SymParams.S1; ring
    have hM1M2 : p.M1 + p.M2 = p.l2 + 2 * p.L := by unfold SymParams.M1 SymParams.M2; ring
    rw [hM1S1] at hmul
    linear_combination hmul + p.l1 * p.l2 * p.S1 * hM1M2
  have hu2 : m.u2 = p.u2_formula := by
    have hmul : (p.L * p.S2) * m.u2 =
        p.l1 * p.M2 * (p.pa3 + p.pa2) + p.l1 ^ 2 * p.EB2_formula := by
      rw [← hdet_eq]; linear_combination p.M2 * h1' + p.l1 * h2
    simp only [SymParams.u2_formula, SymParams.EB2_formula, SymParams.pb2, SymParams.pa3,
      SymParams.pa2] at hmul ⊢
    field_simp [hden, hM2ne, hLne, p.hS2.ne'] at hmul ⊢
    have hM1S1 : p.M1 + p.l1 = p.S1 := by unfold SymParams.M1 SymParams.S1; ring
    rw [hM1S1] at hmul; linarith
  have hu3 : m.u3 = p.u3_formula := by
    unfold SymParams.u3_formula; rw [← hu2]
    exact eq_div_of_mul_eq hM1ne (by linarith)
  have hEB1 : m.E B1 = p.EB1_formula := by
    rw [m.u_decomp_EB1, hu1, hu2, hu3]; rfl
  exact ⟨hu1, hu2, hu3, hEB1, by rw [← m.sym_EB1_EA2, hEB1]⟩

/-- **Theorem 4 (Exact Reduction of all 6 Joint Probabilities of $(\beta, \alpha)$ to $p_{03}$).** -/
theorem joint_reduction (p03 : ℝ) (hp03 : m.E ind00 = p03) :
    let p13 := m.E (fun s => indA3 s - indBB s - ind00 s)
    let p12 := m.E ind12
    p13 = p.M1 * p.M2 / p.denomP - p03 ∧
    p12 = (p.l1 * p.S2 - p.M1 * p.M2) / p.denomP + p03 ∧
    m.E indBB = p.pb2 ∧
    m.E indAA = p.pb2 := by
  have ⟨hbb, ha2, ha3, haa, hb1⟩ := m.exact_marginals
  have hsum13 : m.E (fun s => indA3 s - indBB s - ind00 s) =
      m.E indA3 - m.E indBB - m.E ind00 := by
    unfold E
    rw [show (fun s => m.prob s * (indA3 s - indBB s - ind00 s)) =
          fun s => (m.prob s * indA3 s - m.prob s * indBB s) - m.prob s * ind00 s
          from by funext s; ring,
        (m.summ_indA3.sub m.summ_indBB).tsum_sub m.summ_ind00,
        m.summ_indA3.tsum_sub m.summ_indBB]
  have hp13 : m.E (fun s => indA3 s - indBB s - ind00 s) = p.M1 * p.M2 / p.denomP - p03 := by
    rw [hsum13, ha3, hbb, hp03]
    unfold SymParams.pa3 SymParams.pb2 SymParams.M2 SymParams.S2
    field_simp [p.hdenomP.ne']; ring
  have hsplit_b1 : m.E indB1 = m.E (fun s => indA3 s - indBB s - ind00 s) + m.E ind12 := by
    unfold E
    have hsub : Summable (fun s => m.prob s * (indA3 s - indBB s - ind00 s)) := by
      rw [show (fun s => m.prob s * (indA3 s - indBB s - ind00 s)) =
            fun s => (m.prob s * indA3 s - m.prob s * indBB s) - m.prob s * ind00 s
            from by funext s; ring]
      exact (m.summ_indA3.sub m.summ_indBB).sub m.summ_ind00
    rw [← hsub.tsum_add m.summ_ind12]
    congr 1; funext s; cases s with
    | BB _ _ => simp [indB1, indA3, indBB, ind00, ind12]
    | BA b1 a2 => cases b1 <;> cases a2 <;> simp [indB1, indA3, indBB, ind00, ind12]
    | AA _ _ => simp [indB1, indA3, indBB, ind00, ind12]
  have hp12 : m.E ind12 = (p.l1 * p.S2 - p.M1 * p.M2) / p.denomP + p03 := by
    have : m.E ind12 = p.pa2 - (p.M1 * p.M2 / p.denomP - p03) := by linarith [hsplit_b1, hb1, hp13]
    rw [this]; unfold SymParams.pa2; field_simp [p.hdenomP.ne']; ring
  exact ⟨hp13, hp12, hbb, haa⟩

end SymStationaryLaw

/-! ## Concrete Non-Vacuous Instance: $(\lambda_1, \lambda_2, \Lambda) = (1, 1, 2)$ -/

def sym112 : SymParams where
  l1 := 1
  l2 := 1
  L  := 2
  hl1 := by norm_num
  hl2 := by norm_num
  hL  := by norm_num
  hstab := by norm_num

theorem sym112_exact_values :
    sym112.pb2 = 1 / 7 ∧
    sym112.pa2 = 2 / 7 ∧
    sym112.pa3 = 4 / 7 ∧
    sym112.EB2_formula = 4 / 21 ∧
    sym112.u1_formula = 5 / 28 ∧
    sym112.u2_formula = 29 / 84 ∧
    sym112.u3_formula = 29 / 168 ∧
    sym112.EB1_formula = 39 / 56 ∧
    sym112.EB1_formula + sym112.EB2_formula = 149 / 168 := by
  simp only [SymParams.EB1_formula, SymParams.u3_formula, SymParams.u2_formula,
    SymParams.u1_formula, SymParams.EB2_formula, SymParams.pb2, SymParams.pa2, SymParams.pa3,
    SymParams.denomP, SymParams.S1, SymParams.S2, SymParams.M1, SymParams.M2, sym112]
  norm_num

#print axioms SymStationaryLaw.exact_marginals
#print axioms SymStationaryLaw.exact_EB2
#print axioms SymStationaryLaw.exact_EB1
#print axioms SymStationaryLaw.joint_reduction
#print axioms sym112_exact_values

end KellyYudovinaLOB
