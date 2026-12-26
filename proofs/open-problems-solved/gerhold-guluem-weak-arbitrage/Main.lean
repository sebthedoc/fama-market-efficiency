import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
The second sentence of Conjecture 5.4 of S. Gerhold and I. C. Gülüm, "Consistency of option prices
under bid-ask spreads" (Mathematical Finance 2020, arXiv 1608.05585v2):
"There is weak arbitrage whenever (5.4), (5.5), and (5.6) hold but (5.7) fails."
Numbers in the comments are those of the arXiv version.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section
namespace GG

/-- The given prices (2.1)-(2.4). Index `i` of calls runs over `1..N t`. -/
structure Panel where
  T : ℕ
  hT : 1 ≤ T
  B : ℕ → ℝ
  B0 : B 0 = 1
  Bpos : ∀ t, 0 < B t
  N : ℕ → ℕ
  Npos : ∀ t, 1 ≤ t → t ≤ T → 1 ≤ N t
  K : ℕ → ℕ → ℝ
  bid : ℕ → ℕ → ℝ
  ask : ℕ → ℕ → ℝ
  Kpos : ∀ t i, 1 ≤ t → t ≤ T → 1 ≤ i → i ≤ N t → 0 < K t i
  Kmono : ∀ t i j, 1 ≤ t → t ≤ T → 1 ≤ i → i < j → j ≤ N t → K t i < K t j
  bidpos : ∀ t i, 1 ≤ t → t ≤ T → 1 ≤ i → i ≤ N t → 0 < bid t i
  bidask : ∀ t i, 1 ≤ t → t ≤ T → 1 ≤ i → i ≤ N t → bid t i ≤ ask t i
  S0b : ℝ
  S0a : ℝ
  S0pos : 0 < S0b
  S0le : S0b ≤ S0a

/-- Discounted strikes, with the auxiliary index 0 (`k_{t,0} = ε`). -/
def Panel.k (P : Panel) (ε : ℝ) (t i : ℕ) : ℝ := if i = 0 then ε else P.K t i / P.B t
/-- Bids with the auxiliary index 0. -/
def Panel.rb (P : Panel) (ε : ℝ) (t i : ℕ) : ℝ := if i = 0 then P.S0b - 2 * ε else P.bid t i
/-- Asks with the auxiliary index 0. -/
def Panel.ra (P : Panel) (t i : ℕ) : ℝ := if i = 0 then P.S0a else P.ask t i

/-- Calendar vertical basket, Definition 5.1 (i)-(iv). -/
structure CVB (P : Panel) (ε : ℝ) where
  u : ℕ
  hu : 1 ≤ u
  huT : u + 1 ≤ P.T
  σ : ℕ → ℝ
  x : ℕ → ℝ
  I : ℕ → ℕ
  J : ℕ → ℕ
  h1 : σ 1 = -1 ∨ σ 1 = 1
  hσ : ∀ t, 2 ≤ t → t ≤ u → σ t = Real.sign (x (t - 1) - x t)
  hJ : ∀ t, 1 ≤ t → t ≤ u → J t ≤ P.N t ∧ P.k ε t (J t) = x t + σ t * ε
  hI : ∀ t, 2 ≤ t → t ≤ u →
    I t ≤ P.N t ∧ (P.k ε t (I t) ≤ x (t - 1) + σ t * ε ∨ I t = 0)

/-- Bid price of a basket. The cash term on `σ₁ = -1` is `c * ε`: `c = 2` is formula (5.2) as
printed, `c = -2` is the bid that the contract (5.1) and Lemma 5.2 give. -/
def CVB.bid {P : Panel} {ε : ℝ} (V : CVB P ε) (c : ℝ) : ℝ :=
  P.rb ε 1 (V.J 1) + (∑ t ∈ Finset.Icc 2 V.u, (P.rb ε t (V.J t) - P.ra t (V.I t)))
    + (if V.σ 1 = -1 then c * ε else 0)

/-- The shifted strike `k_{s,j} - ε σ_s`. -/
def CVB.y {P : Panel} {ε : ℝ} (V : CVB P ε) : ℝ := P.k ε V.u (V.J V.u) - ε * V.σ V.u

/-- (5.4) -/
def C54 (P : Panel) (ε c : ℝ) : Prop := ∀ (V : CVB P ε) (t u i l : ℕ),
  V.u < t → t ≤ P.T → V.u < u → u ≤ P.T → i ≤ P.N t → l ≤ P.N u →
  P.k ε t i + ε < V.y → V.y < P.k ε u l + ε →
  (V.bid c - P.ra t i) / (V.y - P.k ε t i - ε) ≤ (P.ra u l - V.bid c) / (P.k ε u l + ε - V.y)
/-- (5.5) -/
def C55 (P : Panel) (ε c : ℝ) : Prop := ∀ (V : CVB P ε) (u l : ℕ),
  V.u < u → u ≤ P.T → l ≤ P.N u → V.y < P.k ε u l + ε →
  -1 ≤ (P.ra u l - V.bid c) / (P.k ε u l + ε - V.y)
/-- (5.6) -/
def C56 (P : Panel) (ε c : ℝ) : Prop := ∀ (V : CVB P ε) (t i : ℕ),
  V.u < t → t ≤ P.T → i ≤ P.N t → P.k ε t i + ε ≤ V.y → V.bid c - P.ra t i ≤ 0
/-- (5.7) -/
def C57 (P : Panel) (ε c : ℝ) : Prop := ∀ (V : CVB P ε) (t i : ℕ),
  V.u < t → t ≤ P.T → i ≤ P.N t → P.k ε t i + ε < V.y → V.bid c - P.ra t i = 0 → P.ra t i = 0

/-- A path: at each date (bid, reference price, ask) of the underlying. -/
abbrev Path := ℕ → ℝ × ℝ × ℝ

/-- (2.5), (2.6), (2.7) along one path. -/
def Adm (P : Panel) (ε : ℝ) (w : Path) : Prop := ∀ t, 1 ≤ t → t ≤ P.T →
  0 < (w t).1 ∧ (w t).1 ≤ (w t).2.1 ∧ (w t).2.1 ≤ (w t).2.2 ∧
  (w t).2.2 - (w t).1 ≤ ε * P.B t ∧ ε * P.B t ≤ (w t).2.1

/-- Semi-static portfolio, Definition 2.8 (i): positions held from `t-1` to `t` are Borel functions
of the prices at the dates `1..t-1`. -/
structure Portfolio where
  φ0 : ℕ → Path → ℝ
  φ1 : ℕ → Path → ℝ
  φ : ℕ → ℕ → ℝ
  meas0 : ∀ t, Measurable (φ0 t)
  meas1 : ∀ t, Measurable (φ1 t)
  past0 : ∀ t w w', (∀ u, 1 ≤ u → u < t → w u = w' u) → φ0 t w = φ0 t w'
  past1 : ∀ t w w', (∀ u, 1 ≤ u → u < t → w u = w' u) → φ1 t w = φ1 t w'

/-- Payoff at date `t` of the calls in the portfolio. -/
def Portfolio.pay (Φ : Portfolio) (P : Panel) (t : ℕ) (w : Path) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (P.N t), Φ.φ t i * max ((w t).2.1 - P.K t i) 0

/-- Self-financing, Definition 2.8 (ii), with the factor `B(t+1)/B(t)` as printed. -/
def Portfolio.SF (Φ : Portfolio) (P : Panel) : Prop := ∀ t, 1 ≤ t → t < P.T → ∀ w : Path,
  (∀ u, 1 ≤ u → u ≤ t → 0 < (w u).1 ∧ 0 < (w u).2.1 ∧ 0 < (w u).2.2) →
  Φ.φ0 (t + 1) w = P.B (t + 1) / P.B t * Φ.φ0 t w + Φ.pay P t w
    - max (Φ.φ1 (t + 1) w - Φ.φ1 t w) 0 * (w t).2.2
    + max (-(Φ.φ1 (t + 1) w - Φ.φ1 t w)) 0 * (w t).1

/-- The constant path 0, at which the initial (deterministic) positions are read. -/
def w0 : Path := fun _ => (0, 0, 0)

/-- Initial portfolio value, Definition 2.8 (iii). -/
def Portfolio.cost (Φ : Portfolio) (P : Panel) : ℝ :=
  Φ.φ0 1 w0 + max (Φ.φ1 1 w0) 0 * P.S0a - max (-(Φ.φ1 1 w0)) 0 * P.S0b
    + ∑ t ∈ Finset.Icc 1 P.T, ∑ i ∈ Finset.Icc 1 (P.N t),
        (max (Φ.φ t i) 0 * P.ask t i - max (-(Φ.φ t i)) 0 * P.bid t i)

/-- Liquidation value, Definition 2.8 (iv). -/
def Portfolio.liq (Φ : Portfolio) (P : Panel) (w : Path) : ℝ :=
  P.B P.T / P.B (P.T - 1) * Φ.φ0 P.T w + Φ.pay P P.T w
    - max (-(Φ.φ1 P.T w)) 0 * (w P.T).2.2 + max (Φ.φ1 P.T w) 0 * (w P.T).1

/-- Model-independent arbitrage, Definition 2.9. -/
def MIArb (P : Panel) (ε : ℝ) : Prop :=
  ∃ Φ : Portfolio, Φ.SF P ∧ Φ.cost P < 0 ∧ ∀ w, Adm P ε w → 0 ≤ Φ.liq P w

/-- Model, Definition 2.1, with (2.6) and (2.7), all of them almost surely. -/
structure Model (P : Panel) (ε : ℝ) where
  Ω : Type
  fin : Fintype Ω
  p : Ω → ℝ
  p0 : ∀ ω, 0 ≤ p ω
  p1 : ∑ ω, p ω = 1
  ℱ : ℕ → MeasurableSpace Ω
  mono : Monotone ℱ
  S : Ω → Path
  adapted : ∀ t, @Measurable _ _ (ℱ t) _ (fun ω => S ω t)
  adm : ∀ ω, 0 < p ω → Adm P ε (S ω)

/-- Weak arbitrage, Definition 2.10. -/
def WeakArb (P : Panel) (ε : ℝ) : Prop :=
  ¬ MIArb P ε ∧ ∀ M : Model P ε, ∃ Φ : Portfolio, Φ.SF P ∧ Φ.cost P ≤ 0 ∧
    (∀ ω, 0 < M.p ω → 0 ≤ Φ.liq P (M.S ω)) ∧ ∃ ω, 0 < M.p ω ∧ 0 < Φ.liq P (M.S ω)

open Classical in
/-- `ε`-consistency, Definitions 2.2 and 2.4. The martingale property is stated by sums over the
events of the past. -/
def Consistent (P : Panel) (ε : ℝ) : Prop :=
  P.S0a - P.S0b ≤ ε ∧ ∃ M : Model P ε, 
    (∀ t i, 1 ≤ t → t ≤ P.T → 1 ≤ i → i ≤ P.N t →
      P.bid t i ≤ (letI := M.fin; ∑ ω, M.p ω * max ((M.S ω t).2.1 / P.B t - P.K t i / P.B t) 0) ∧
      (letI := M.fin; ∑ ω, M.p ω * max ((M.S ω t).2.1 / P.B t - P.K t i / P.B t) 0) ≤ P.ask t i) ∧
    ∃ X : ℕ → M.Ω → ℝ, (∀ t, @Measurable _ _ (M.ℱ t) _ (X t)) ∧
      (∀ ω, 0 < M.p ω → P.S0b ≤ X 0 ω ∧ X 0 ω ≤ P.S0a) ∧
      (∀ t ω, 1 ≤ t → t ≤ P.T → 0 < M.p ω → (M.S ω t).1 ≤ X t ω ∧ X t ω ≤ (M.S ω t).2.2) ∧
      ∀ t, t < P.T → ∀ A : Set M.Ω, @MeasurableSet _ (M.ℱ t) A →
        (letI := M.fin; ∑ ω, if ω ∈ A then M.p ω * (X (t + 1) ω / P.B (t + 1)) else 0) =
        (letI := M.fin; ∑ ω, if ω ∈ A then M.p ω * (X t ω / P.B t) else 0)

/-- The panel that keeps only the quotes of date `t` (as the single maturity 1). -/
def Panel.date (P : Panel) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ P.T) : Panel where
  T := 1
  hT := le_refl 1
  B := fun s => if s = 0 then 1 else P.B t
  B0 := by simp
  Bpos := by intro s; split_ifs; exacts [one_pos, P.Bpos t]
  N := fun _ => P.N t
  Npos := fun _ _ _ => P.Npos t h1 h2
  K := fun _ => P.K t
  bid := fun _ => P.bid t
  ask := fun _ => P.ask t
  Kpos := fun _ i _ _ => P.Kpos t i h1 h2
  Kmono := fun _ i j _ _ => P.Kmono t i j h1 h2
  bidpos := fun _ i _ _ => P.bidpos t i h1 h2
  bidask := fun _ i _ _ => P.bidask t i h1 h2
  S0b := P.S0b
  S0a := P.S0a
  S0pos := P.S0pos
  S0le := P.S0le

/-- All discounted strikes exceed `ε` (assumption of Theorem 5.3). -/
def Strikes (P : Panel) (ε : ℝ) : Prop :=
  ∀ t i, 1 ≤ t → t ≤ P.T → 1 ≤ i → i ≤ P.N t → ε < P.K t i / P.B t

/-- The second sentence of Conjecture 5.4 at one spread bound `ε`, with cash term `c` in the bid. -/
def WeakClause (ε c : ℝ) : Prop := ∀ P : Panel, Strikes P ε →
  C54 P ε c → C55 P ε c → C56 P ε c → ¬ C57 P ε c → WeakArb P ε

/-! ### Panel A -/

/-- Two dates; stock 6ε; calls at date 1 with strikes 3ε, 15ε and prices 5ε, 2ε; one call at date 2
with strike 5ε and price 2ε. -/
def pA (ε : ℝ) (h : 0 < ε) : Panel where
  T := 2
  hT := by norm_num
  B := fun _ => 1
  B0 := rfl
  Bpos := fun _ => one_pos
  N := fun t => if t = 1 then 2 else 1
  Npos := by intro t _ _; split_ifs <;> norm_num
  K := fun t i => if t = 1 then (if i = 1 then 3 * ε else 15 * ε) else 5 * ε
  bid := fun t i => if t = 1 then (if i = 1 then 5 * ε else 2 * ε) else 2 * ε
  ask := fun t i => if t = 1 then (if i = 1 then 5 * ε else 2 * ε) else 2 * ε
  Kpos := by intro t i _ _ _ _; split_ifs <;> linarith
  Kmono := by
    intro t i j _ _ hi hij hj
    split_ifs at * <;> first | linarith | omega
  bidpos := by intro t i _ _ _ _; split_ifs <;> linarith
  bidask := fun _ _ _ _ _ _ => le_refl _
  S0b := 6 * ε
  S0a := 6 * ε
  S0pos := by linarith
  S0le := le_refl _

/-- Every basket of panel A: its point (shifted strike, bid). -/
lemma pA_points {ε : ℝ} (h : 0 < ε) (V : CVB (pA ε h) ε) : V.u = 1 ∧
    ((V.y = 2 * ε ∧ V.bid (-2) = 2 * ε) ∨ (V.y = 0 ∧ V.bid (-2) = 4 * ε) ∨
     (V.y = 4 * ε ∧ V.bid (-2) = 3 * ε) ∨ (V.y = 2 * ε ∧ V.bid (-2) = 5 * ε) ∨
     (V.y = 16 * ε ∧ V.bid (-2) = 0) ∨ (V.y = 14 * ε ∧ V.bid (-2) = 2 * ε)) := by
  have hu : V.u = 1 := by
    have := V.hu; have h2 := V.huT; have : (pA ε h).T = 2 := rfl; omega
  refine ⟨hu, ?_⟩
  have hJ : V.J 1 ≤ 2 := (V.hJ 1 le_rfl V.hu).1
  have hb : Finset.Icc 2 V.u = ∅ := by rw [hu]; rfl
  unfold CVB.y CVB.bid
  rw [hb, hu]
  have hne : ¬ ((1 : ℝ) = -1) := by norm_num
  rcases V.h1 with s | s <;> rw [s] <;> interval_cases (V.J 1) <;>
    simp only [Panel.k, Panel.rb, pA, Finset.sum_empty, hne, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, div_one, ite_true, ite_false, reduceIte]
  · left; constructor <;> ring
  · right; right; left; constructor <;> ring
  · right; right; right; right; left; constructor <;> ring
  · right; left; constructor <;> ring
  · right; right; right; left; constructor <;> ring
  · right; right; right; right; right; constructor <;> ring

lemma pA_k0 {ε : ℝ} (h : 0 < ε) (t : ℕ) : (pA ε h).k ε t 0 = ε := by simp [Panel.k]
lemma pA_k1 {ε : ℝ} (h : 0 < ε) : (pA ε h).k ε 2 1 = 5 * ε := by simp [Panel.k, pA]
lemma pA_r0 {ε : ℝ} (h : 0 < ε) (t : ℕ) : (pA ε h).ra t 0 = 6 * ε := by simp [Panel.ra, pA]
lemma pA_r1 {ε : ℝ} (h : 0 < ε) : (pA ε h).ra 2 1 = 2 * ε := by simp [Panel.ra, pA]

lemma pA_54 {ε : ℝ} (h : 0 < ε) : C54 (pA ε h) ε (-2) := by
  intro V t u i l h1 h2 h3 h4 hi hl g1 g2
  obtain ⟨hu, hp⟩ := pA_points h V
  have h2' : t ≤ 2 := h2
  have h4' : u ≤ 2 := h4
  obtain rfl : t = 2 := by omega
  obtain rfl : u = 2 := by omega
  have hi' : i ≤ 1 := hi
  have hl' : l ≤ 1 := hl
  have q1 : 0 < V.y - (pA ε h).k ε 2 i - ε := by linarith
  have q2 : 0 < (pA ε h).k ε 2 l + ε - V.y := by linarith
  rw [div_le_div_iff₀ q1 q2]
  have e2 := mul_pos h h
  interval_cases i <;> interval_cases l <;>
    simp only [pA_k0, pA_k1, pA_r0, pA_r1] at * <;>
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rw [a] at g1 g2 ⊢ <;> rw [b] <;> first | (exfalso; linarith) | nlinarith

lemma pA_55 {ε : ℝ} (h : 0 < ε) : C55 (pA ε h) ε (-2) := by
  intro V u l h3 h4 hl g2
  obtain ⟨hu, hp⟩ := pA_points h V
  have h4' : u ≤ 2 := h4
  obtain rfl : u = 2 := by omega
  have hl' : l ≤ 1 := hl
  have q2 : 0 < (pA ε h).k ε 2 l + ε - V.y := by linarith
  rw [le_div_iff₀ q2]
  interval_cases l <;> simp only [pA_k0, pA_k1, pA_r0, pA_r1] at * <;>
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rw [a] at g2 ⊢ <;> rw [b] <;> linarith

lemma pA_56 {ε : ℝ} (h : 0 < ε) : C56 (pA ε h) ε (-2) := by
  intro V t i h1 h2 hi g1
  obtain ⟨hu, hp⟩ := pA_points h V
  have h2' : t ≤ 2 := h2
  obtain rfl : t = 2 := by omega
  have hi' : i ≤ 1 := hi
  interval_cases i <;> simp only [pA_k0, pA_k1, pA_r0, pA_r1] at * <;>
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rw [a] at g1 <;> rw [b] <;> linarith

/-- The basket that breaks (5.7): the earlier call with strike 15ε, `σ₁ = 1`. -/
def vA (ε : ℝ) (h : 0 < ε) : CVB (pA ε h) ε where
  u := 1
  hu := le_rfl
  huT := le_rfl
  σ := fun _ => 1
  x := fun _ => 14 * ε
  I := fun _ => 0
  J := fun _ => 2
  h1 := Or.inr rfl
  hσ := by intro t h1 h2; omega
  hJ := by
    intro t h1 h2
    obtain rfl : t = 1 := by omega
    refine ⟨le_rfl, ?_⟩
    simp [Panel.k, pA]; ring
  hI := by intro t h1 h2; omega

lemma pA_57 {ε : ℝ} (h : 0 < ε) : ¬ C57 (pA ε h) ε (-2) := by
  intro H
  have hy : (vA ε h).y = 14 * ε := by simp [CVB.y, vA, Panel.k, pA]; ring
  have hb : (vA ε h).bid (-2) = 2 * ε := by
    have hne : ¬ ((1 : ℝ) = -1) := by norm_num
    simp [CVB.bid, vA, Panel.rb, pA, hne]
  have := H (vA ε h) 2 1 (by simp [vA]) le_rfl le_rfl
    (by rw [hy, pA_k1]; linarith) (by rw [hb, pA_r1]; ring)
  rw [pA_r1] at this
  linarith

/-- The stock flip: 2/3 of a share, short one early call at 3ε, long 1/3 of the later call.
At date 1 the share is sold if the reference price is below 3ε; otherwise one share is sold. -/
def flip (ε : ℝ) : Portfolio where
  φ0 := fun t w => if t = 2 then
      (if (w 1).2.1 < 3 * ε then 2 / 3 * (w 1).1 else (w 1).1 - ((w 1).2.1 - 3 * ε)) else 0
  φ1 := fun t w => if t = 1 then 2 / 3 else if t = 2 then
      (if (w 1).2.1 < 3 * ε then 0 else -(1 / 3)) else 0
  φ := fun t i => if t = 1 then (if i = 1 then -1 else 0) else 1 / 3
  meas0 := by
    intro t
    by_cases ht : t = 2
    · simp only [ht, ite_true]
      refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ ?_ <;> fun_prop
    · simp only [ht, ite_false]; exact measurable_const
  meas1 := by
    intro t
    by_cases ht : t = 1
    · simp only [ht, ite_true]; exact measurable_const
    · by_cases ht2 : t = 2
      · simp only [ht, ht2, ite_true, ite_false]
        have : ¬ ((2 : ℕ) = 1) := by norm_num
        simp only [this, ite_false]
        exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
          measurable_const measurable_const
      · simp only [ht, ht2, ite_false]; exact measurable_const
  past0 := by
    intro t w w' hw
    by_cases ht : t = 2
    · subst ht; rw [hw 1 le_rfl (by norm_num)]
    · simp only [ht, ite_false]
  past1 := by
    intro t w w' hw
    by_cases ht : t = 2
    · subst ht; rw [hw 1 le_rfl (by norm_num)]
    · simp only [ht, ite_false]

lemma icc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide

lemma pA_MI {ε : ℝ} (h : 0 < ε) : MIArb (pA ε h) ε := by
  refine ⟨flip ε, ?_, ?_, ?_⟩
  · intro t h1 h2 w hw
    have h2' : t < 2 := h2
    obtain rfl : t = 1 := by omega
    have hpos := hw 1 le_rfl le_rfl
    have m1 : max (0 - 2 / 3 : ℝ) 0 = 0 := by norm_num
    have m2 : max (-(0 - 2 / 3) : ℝ) 0 = 2 / 3 := by norm_num
    have m3 : max (-(1 / 3) - 2 / 3 : ℝ) 0 = 0 := by norm_num
    have m4 : max (-(-(1 / 3) - 2 / 3) : ℝ) 0 = 1 := by norm_num
    by_cases hc : (w 1).2.1 < 3 * ε
    · have m5 : max ((w 1).2.1 - 3 * ε) 0 = 0 := max_eq_right (by linarith)
      simp [flip, Portfolio.pay, pA, icc12, hc, m5]
      norm_num
    · have m5 : max ((w 1).2.1 - 3 * ε) 0 = (w 1).2.1 - 3 * ε := max_eq_left (by linarith)
      simp [flip, Portfolio.pay, pA, icc12, hc, m5]
      norm_num
      ring
  · have m1 : max (2 / 3 : ℝ) 0 = 2 / 3 := by norm_num
    have m2 : max (-(2 / 3) : ℝ) 0 = 0 := by norm_num
    have m3 : max (1 / 3 : ℝ) 0 = 1 / 3 := by norm_num
    have m4 : max (-(1 / 3) : ℝ) 0 = 0 := by norm_num
    have m5 : max (-1 : ℝ) 0 = 0 := by norm_num
    have m6 : max (-(-1) : ℝ) 0 = 1 := by norm_num
    simp only [Portfolio.cost, flip, pA, icc12, Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num),
      reduceIte, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, Finset.Icc_self, Finset.sum_singleton,
      m1, m2, m3, m4, m5, m6, neg_zero, max_self]
    linarith
  · intro w hw
    obtain ⟨a1, a2, a3, a4, a5⟩ := hw 1 le_rfl (by simp [pA])
    obtain ⟨b1, b2, b3, b4, b5⟩ := hw 2 (by norm_num) le_rfl
    simp only [pA, mul_one] at a4 a5 b4 b5
    have m1 : max (-(1 / 3) : ℝ) 0 = 0 := by norm_num
    have m2 : max (-(-(1 / 3)) : ℝ) 0 = 1 / 3 := by norm_num
    have g0 := le_max_right ((w 2).2.1 - 5 * ε) 0
    have g1 := le_max_left ((w 2).2.1 - 5 * ε) 0
    by_cases hc : (w 1).2.1 < 3 * ε
    · simp only [Portfolio.liq, Portfolio.pay, flip, pA, hc, reduceIte, OfNat.ofNat_ne_one,
        Finset.Icc_self, Finset.sum_singleton, neg_zero, max_self, div_one, one_mul, zero_mul]
      linarith
    · simp only [Portfolio.liq, Portfolio.pay, flip, pA, hc, reduceIte, OfNat.ofNat_ne_one,
        Finset.Icc_self, Finset.sum_singleton, m1, m2, div_one, one_mul, zero_mul]
      linarith

/-- A model on two states for one date: probability 3/4 and 1/4. -/
def twoState (P : Panel) (ε : ℝ) (hT : P.T = 1) (a b : ℝ × ℝ × ℝ)
    (ha : 0 < a.1 ∧ a.1 ≤ a.2.1 ∧ a.2.1 ≤ a.2.2 ∧ a.2.2 - a.1 ≤ ε * P.B 1 ∧ ε * P.B 1 ≤ a.2.1)
    (hb : 0 < b.1 ∧ b.1 ≤ b.2.1 ∧ b.2.1 ≤ b.2.2 ∧ b.2.2 - b.1 ≤ ε * P.B 1 ∧ ε * P.B 1 ≤ b.2.1) :
    Model P ε where
  Ω := Bool
  fin := inferInstance
  p := fun ω => if ω then 3 / 4 else 1 / 4
  p0 := by intro ω; split_ifs <;> norm_num
  p1 := by simp; norm_num
  ℱ := fun t => if t = 0 then ⊥ else ⊤
  mono := by
    intro s t hst
    beta_reduce
    split_ifs with h1 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  S := fun ω t => if t = 0 then (0, 0, 0) else if ω then a else b
  adapted := by
    intro t
    by_cases ht : t = 0
    · simp only [ht, ite_true]; exact @measurable_const _ _ _ (_) _
    · intro s _
      have e : (if t = 0 then ⊥ else ⊤ : MeasurableSpace Bool) = ⊤ := by simp [ht]
      rw [e]; exact MeasurableSpace.measurableSet_top
  adm := by
    intro ω _ t h1 h2
    obtain rfl : t = 1 := by omega
    cases ω
    · simpa using hb
    · simpa using ha

lemma date_consistent (P : Panel) (ε m : ℝ) (hT : P.T = 1) (hB : P.B 1 = 1) (hS : P.S0a - P.S0b ≤ ε)
    (hm : P.S0b ≤ m ∧ m ≤ P.S0a) (a b : ℝ × ℝ × ℝ) (xa xb : ℝ)
    (ha : 0 < a.1 ∧ a.1 ≤ a.2.1 ∧ a.2.1 ≤ a.2.2 ∧ a.2.2 - a.1 ≤ ε * P.B 1 ∧ ε * P.B 1 ≤ a.2.1)
    (hb : 0 < b.1 ∧ b.1 ≤ b.2.1 ∧ b.2.1 ≤ b.2.2 ∧ b.2.2 - b.1 ≤ ε * P.B 1 ∧ ε * P.B 1 ≤ b.2.1)
    (hxa : a.1 ≤ xa ∧ xa ≤ a.2.2) (hxb : b.1 ≤ xb ∧ xb ≤ b.2.2)
    (hmean : 3 / 4 * xa + 1 / 4 * xb = m)
    (hq : ∀ i, 1 ≤ i → i ≤ P.N 1 →
      P.bid 1 i ≤ 3 / 4 * max (a.2.1 - P.K 1 i) 0 + 1 / 4 * max (b.2.1 - P.K 1 i) 0 ∧
      3 / 4 * max (a.2.1 - P.K 1 i) 0 + 1 / 4 * max (b.2.1 - P.K 1 i) 0 ≤ P.ask 1 i) :
    Consistent P ε := by
  have hsum : ∀ f : Bool → ℝ,
      @Finset.sum Bool ℝ _ (@Finset.univ Bool (twoState P ε hT a b ha hb).fin) f
        = f true + f false := fun f => Fintype.sum_bool f
  refine ⟨hS, twoState P ε hT a b ha hb, ?_, ?_⟩
  · intro t i h1 h2 h3 h4
    obtain rfl : t = 1 := by omega
    have := hq i h3 h4
    have e := hsum (fun ω => (twoState P ε hT a b ha hb).p ω *
      max (((twoState P ε hT a b ha hb).S ω 1).2.1 / P.B 1 - P.K 1 i / P.B 1) 0)
    have e' : 3 / 4 * max (a.2.1 - P.K 1 i) 0 + 1 / 4 * max (b.2.1 - P.K 1 i) 0 =
        (twoState P ε hT a b ha hb).p true *
          max (((twoState P ε hT a b ha hb).S true 1).2.1 / P.B 1 - P.K 1 i / P.B 1) 0 +
        (twoState P ε hT a b ha hb).p false *
          max (((twoState P ε hT a b ha hb).S false 1).2.1 / P.B 1 - P.K 1 i / P.B 1) 0 := by
      simp [twoState, hB]
    rw [e'] at this
    exact ⟨this.1.trans (le_of_eq e.symm), (le_of_eq e).trans this.2⟩
  · refine ⟨fun t (ω : Bool) => if t = 0 then m else if ω = true then xa else xb, ?_, ?_, ?_, ?_⟩
    · intro t
      by_cases ht : t = 0
      · simp only [ht, ite_true]; exact @measurable_const _ _ _ (_) _
      · intro s _
        have e : (twoState P ε hT a b ha hb).ℱ t = ⊤ := ite_eq_right ht
        rw [e]; exact MeasurableSpace.measurableSet_top
    · intro ω _; simpa using hm
    · intro t ω h1 h2 _
      obtain rfl : t = 1 := by omega
      cases ω
      · simpa [twoState] using hxb
      · simpa [twoState] using hxa
    · intro t h1 A hA
      obtain rfl : t = 0 := by omega
      have hA' : A = ∅ ∨ A = Set.univ := by
        have : @MeasurableSet Bool ⊥ A := hA
        exact MeasurableSpace.measurableSet_bot_iff.mp this
      rcases hA' with rfl | rfl
      · simp
      · refine (hsum _).trans (Eq.trans ?_ (hsum _).symm)
        refine (congrArg₂ (· + ·) (ite_eq_left (Set.mem_univ _))
          (ite_eq_left (Set.mem_univ _))).trans (Eq.trans ?_ (congrArg₂ (· + ·)
          (ite_eq_left (Set.mem_univ _)) (ite_eq_left (Set.mem_univ _))).symm)
        simp [twoState, hB, P.B0]
        linarith

lemma pA_dates {ε : ℝ} (h : 0 < ε) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ (pA ε h).T) :
    Consistent ((pA ε h).date t h1 h2) ε := by
  have h2' : t ≤ 2 := h2
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · refine date_consistent _ ε (6 * ε) rfl (by simp [Panel.date, pA])
      (by simp [Panel.date, pA]; exact h.le) (by simp [Panel.date, pA])
      (ε / 2, ε, ε) (45 / 2 * ε, 23 * ε, 23 * ε) (ε / 2) (45 / 2 * ε) ?_ ?_ ?_ ?_ (by ring) ?_
    · simp only [Panel.date, pA]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
    · simp only [Panel.date, pA]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
    · constructor <;> dsimp only <;> linarith
    · constructor <;> dsimp only <;> linarith
    · intro i hi1 hi2
      have hi2' : i ≤ 2 := hi2
      have c1 : max (ε - 3 * ε) 0 = 0 := max_eq_right (by linarith)
      have c2 : max (23 * ε - 3 * ε) 0 = 20 * ε := by rw [max_eq_left (by linarith)]; ring
      have c3 : max (ε - 15 * ε) 0 = 0 := max_eq_right (by linarith)
      have c4 : max (23 * ε - 15 * ε) 0 = 8 * ε := by rw [max_eq_left (by linarith)]; ring
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;>
        simp only [Panel.date, pA, reduceIte, OfNat.ofNat_ne_one, c1, c2, c3, c4] <;>
        constructor <;> linarith
  · refine date_consistent _ ε (6 * ε) rfl (by simp [Panel.date, pA])
      (by simp [Panel.date, pA]; exact h.le) (by simp [Panel.date, pA])
      (6 * ε, 7 * ε, 7 * ε) (6 * ε, 7 * ε, 7 * ε) (6 * ε) (6 * ε) ?_ ?_ ?_ ?_ (by ring) ?_
    · simp only [Panel.date, pA]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
    · simp only [Panel.date, pA]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
    · constructor <;> dsimp only <;> linarith
    · constructor <;> dsimp only <;> linarith
    · intro i hi1 hi2
      have c1 : max (7 * ε - 5 * ε) 0 = 2 * ε := by rw [max_eq_left (by linarith)]; ring
      simp only [Panel.date, pA, reduceIte, OfNat.ofNat_ne_one, c1]
      constructor <;> linarith

/-- Panel A, for every spread bound: strikes above `ε`, each date consistent on its own, (5.4)-(5.6)
hold, (5.7) fails, and there is a model-independent arbitrage, so by definition no weak arbitrage. -/
theorem panelA (ε : ℝ) (h : 0 < ε) : ∃ P : Panel, Strikes P ε ∧
    (∀ t h1 h2, Consistent (P.date t h1 h2) ε) ∧
    C54 P ε (-2) ∧ C55 P ε (-2) ∧ C56 P ε (-2) ∧ ¬ C57 P ε (-2) ∧ MIArb P ε ∧ ¬ WeakArb P ε := by
  refine ⟨pA ε h, ?_, pA_dates h, pA_54 h, pA_55 h, pA_56 h, pA_57 h, pA_MI h,
    fun H => H.1 (pA_MI h)⟩
  intro t i _ _ _ _
  simp only [pA, div_one]
  split_ifs <;> linarith

/-! ### Panel B, for the bid as printed -/

/-- Two dates; stock between 4ε and 5ε; one call at date 1 with strike 4ε and price ε; one call at
date 2 with strike 2ε and price 3ε. The constant price 5ε explains all of it. -/
def pB (ε : ℝ) (h : 0 < ε) : Panel where
  T := 2
  hT := by norm_num
  B := fun _ => 1
  B0 := rfl
  Bpos := fun _ => one_pos
  N := fun _ => 1
  Npos := fun _ _ _ => le_rfl
  K := fun t _ => if t = 1 then 4 * ε else 2 * ε
  bid := fun t _ => if t = 1 then ε else 3 * ε
  ask := fun t _ => if t = 1 then ε else 3 * ε
  Kpos := by intro t i _ _ _ _; split_ifs <;> linarith
  Kmono := by intro t i j _ _ hi hij hj; omega
  bidpos := by intro t i _ _ _ _; split_ifs <;> linarith
  bidask := fun _ _ _ _ _ _ => le_refl _
  S0b := 4 * ε
  S0a := 5 * ε
  S0pos := by linarith
  S0le := by linarith

lemma pB_points {ε : ℝ} (h : 0 < ε) (V : CVB (pB ε h) ε) : V.u = 1 ∧
    ((V.y = 2 * ε ∧ V.bid 2 = 4 * ε) ∨ (V.y = 0 ∧ V.bid 2 = 2 * ε) ∨
     (V.y = 5 * ε ∧ V.bid 2 = 3 * ε) ∨ (V.y = 3 * ε ∧ V.bid 2 = ε)) := by
  have hu : V.u = 1 := by
    have := V.hu; have h2 := V.huT; have : (pB ε h).T = 2 := rfl; omega
  refine ⟨hu, ?_⟩
  have hJ : V.J 1 ≤ 1 := (V.hJ 1 le_rfl V.hu).1
  have hb : Finset.Icc 2 V.u = ∅ := by rw [hu]; rfl
  unfold CVB.y CVB.bid
  rw [hb, hu]
  have hne : ¬ ((1 : ℝ) = -1) := by norm_num
  rcases V.h1 with s | s <;> rw [s] <;> interval_cases (V.J 1) <;>
    simp only [Panel.k, Panel.rb, pB, Finset.sum_empty, hne, one_ne_zero,
      div_one, ite_true, ite_false, reduceIte]
  · left; constructor <;> ring
  · right; right; left; constructor <;> ring
  · right; left; constructor <;> ring
  · right; right; right; constructor <;> ring

lemma pB_k0 {ε : ℝ} (h : 0 < ε) (t : ℕ) : (pB ε h).k ε t 0 = ε := by simp [Panel.k]
lemma pB_k1 {ε : ℝ} (h : 0 < ε) : (pB ε h).k ε 2 1 = 2 * ε := by simp [Panel.k, pB]
lemma pB_r0 {ε : ℝ} (h : 0 < ε) (t : ℕ) : (pB ε h).ra t 0 = 5 * ε := by simp [Panel.ra, pB]
lemma pB_r1 {ε : ℝ} (h : 0 < ε) : (pB ε h).ra 2 1 = 3 * ε := by simp [Panel.ra, pB]

lemma pB_54 {ε : ℝ} (h : 0 < ε) : C54 (pB ε h) ε 2 := by
  intro V t u i l h1 h2 h3 h4 hi hl g1 g2
  obtain ⟨hu, hp⟩ := pB_points h V
  have h2' : t ≤ 2 := h2
  have h4' : u ≤ 2 := h4
  obtain rfl : t = 2 := by omega
  obtain rfl : u = 2 := by omega
  have hi' : i ≤ 1 := hi
  have hl' : l ≤ 1 := hl
  exfalso
  interval_cases i <;> interval_cases l <;>
    simp only [pB_k0, pB_k1, pB_r0, pB_r1] at * <;>
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rw [a] at g1 g2 <;> linarith

lemma pB_55 {ε : ℝ} (h : 0 < ε) : C55 (pB ε h) ε 2 := by
  intro V u l h3 h4 hl g2
  obtain ⟨hu, hp⟩ := pB_points h V
  have h4' : u ≤ 2 := h4
  obtain rfl : u = 2 := by omega
  have hl' : l ≤ 1 := hl
  have q2 : 0 < (pB ε h).k ε 2 l + ε - V.y := by linarith
  rw [le_div_iff₀ q2]
  interval_cases l <;> simp only [pB_k0, pB_k1, pB_r0, pB_r1] at * <;>
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rw [a] at g2 ⊢ <;> rw [b] <;> linarith

lemma pB_56 {ε : ℝ} (h : 0 < ε) : C56 (pB ε h) ε 2 := by
  intro V t i h1 h2 hi g1
  obtain ⟨hu, hp⟩ := pB_points h V
  have h2' : t ≤ 2 := h2
  obtain rfl : t = 2 := by omega
  have hi' : i ≤ 1 := hi
  interval_cases i <;> simp only [pB_k0, pB_k1, pB_r0, pB_r1] at * <;>
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rw [a] at g1 <;> rw [b] <;> linarith

def vB (ε : ℝ) (h : 0 < ε) : CVB (pB ε h) ε where
  u := 1
  hu := le_rfl
  huT := le_rfl
  σ := fun _ => -1
  x := fun _ => 5 * ε
  I := fun _ => 0
  J := fun _ => 1
  h1 := Or.inl rfl
  hσ := by intro t h1 h2; omega
  hJ := by
    intro t h1 h2
    obtain rfl : t = 1 := by omega
    refine ⟨le_rfl, ?_⟩
    simp [Panel.k, pB]; ring
  hI := by intro t h1 h2; omega

lemma pB_57 {ε : ℝ} (h : 0 < ε) : ¬ C57 (pB ε h) ε 2 := by
  intro H
  have hy : (vB ε h).y = 5 * ε := by simp [CVB.y, vB, Panel.k, pB]; ring
  have hb : (vB ε h).bid 2 = 3 * ε := by simp [CVB.bid, vB, Panel.rb, pB]; ring
  have := H (vB ε h) 2 1 (by simp [vB]) le_rfl le_rfl
    (by rw [hy, pB_k1]; linarith) (by rw [hb, pB_r1]; ring)
  rw [pB_r1] at this
  linarith

/-- One state, constant price 5ε, no spread. -/
def mB (ε : ℝ) (h : 0 < ε) : Model (pB ε h) ε where
  Ω := Unit
  fin := inferInstance
  p := fun _ => 1
  p0 := fun _ => zero_le_one
  p1 := by simp
  ℱ := fun _ => ⊤
  mono := fun _ _ _ => le_rfl
  S := fun _ _ => (5 * ε, 5 * ε, 5 * ε)
  adapted := fun _ => @measurable_const _ _ _ (_) _
  adm := by
    intro _ _ t _ _
    simp only [pB]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma pB_consistent {ε : ℝ} (h : 0 < ε) : Consistent (pB ε h) ε := by
  have hsum : ∀ f : Unit → ℝ,
      @Finset.sum Unit ℝ _ (@Finset.univ Unit (mB ε h).fin) f = f () := fun f => by
    change ∑ x : Unit, f x = f ()
    simp
  refine ⟨by simp only [pB]; linarith, mB ε h, ?_, fun _ _ => 5 * ε, ?_, ?_, ?_, ?_⟩
  · intro t i h1 h2 _ _
    have h2' : t ≤ 2 := h2
    have c1 : max (5 * ε - 4 * ε) 0 = ε := by rw [max_eq_left (by linarith)]; ring
    have c2 : max (5 * ε - 2 * ε) 0 = 3 * ε := by rw [max_eq_left (by linarith)]; ring
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl <;>
      refine ⟨le_trans (le_of_eq ?_) (le_of_eq (hsum _).symm),
        le_trans (le_of_eq (hsum _)) (le_of_eq ?_)⟩ <;> simp [mB, pB, c1, c2]
  · intro t; exact @measurable_const _ _ _ (_) _
  · intro _ _; simp only [pB]; constructor <;> linarith
  · intro t _ _ _ _; simp [mB]
  · intro t _ A _; simp [pB]

/-- A portfolio costs at least what it is worth on the constant path. -/
lemma pB_value {ε : ℝ} (h : 0 < ε) (Φ : Portfolio) (hs : Φ.SF (pB ε h)) :
    Φ.liq (pB ε h) (fun _ => (5 * ε, 5 * ε, 5 * ε)) ≤ Φ.cost (pB ε h) := by
  set w : Path := fun _ => (5 * ε, 5 * ε, 5 * ε) with hw
  have p5 : 0 < 5 * ε := by linarith
  have s1 := hs 1 le_rfl (by simp [pB]) w (fun _ _ _ => ⟨p5, p5, p5⟩)
  have e0 : Φ.φ0 1 w = Φ.φ0 1 w0 := Φ.past0 1 _ _ (fun u h1 h2 => by omega)
  have e1 : Φ.φ1 1 w = Φ.φ1 1 w0 := Φ.past1 1 _ _ (fun u h1 h2 => by omega)
  have c1 : max (5 * ε - 4 * ε) 0 = ε := by rw [max_eq_left (by linarith)]; ring
  have c2 : max (5 * ε - 2 * ε) 0 = 3 * ε := by rw [max_eq_left (by linarith)]; ring
  have mm : ∀ z : ℝ, max z 0 - max (-z) 0 = z := by
    intro z
    rcases le_total 0 z with hz | hz
    · rw [max_eq_left hz, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hz, max_eq_left (by linarith)]; ring
  simp only [Portfolio.pay, pB, Finset.Icc_self, Finset.sum_singleton, reduceIte, div_one,
    one_mul, hw, c1, Nat.reduceAdd] at s1
  rw [← hw, e0, e1] at s1
  simp only [Portfolio.liq, Portfolio.cost, Portfolio.pay, pB, Finset.Icc_self, icc12,
    Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num), Finset.sum_singleton, reduceIte, div_one,
    one_mul, OfNat.ofNat_ne_one, Nat.reduceSub]
  have hw2 : w 2 = (5 * ε, 5 * ε, 5 * ε) := rfl
  rw [hw2]
  dsimp only
  rw [c2]
  have m1 := mm (Φ.φ1 2 w - Φ.φ1 1 w0)
  have m2 := mm (Φ.φ1 2 w)
  have m3 := mm (Φ.φ1 1 w0)
  have m4 := mm (Φ.φ 1 1)
  have m5 := mm (Φ.φ 2 1)
  have n0 := mul_nonneg (le_max_right (-(Φ.φ1 1 w0)) 0) h.le
  set a := max (Φ.φ1 2 w - Φ.φ1 1 w0) 0
  set a' := max (-(Φ.φ1 2 w - Φ.φ1 1 w0)) 0
  set b := max (Φ.φ1 2 w) 0
  set b' := max (-(Φ.φ1 2 w)) 0
  set d := max (Φ.φ1 1 w0) 0
  set d' := max (-(Φ.φ1 1 w0)) 0
  set e := max (Φ.φ 1 1) 0
  set e' := max (-(Φ.φ 1 1)) 0
  set f := max (Φ.φ 2 1) 0
  set f' := max (-(Φ.φ 2 1)) 0
  rw [s1, ← m4, ← m5]
  have k1 : (a - a') * ε = (b - b') * ε - (d - d') * ε := by rw [m1, m2, m3]; ring
  linarith

/-- Panel B, for every spread bound and the bid as printed: strikes above `ε`, (5.4)-(5.6) hold,
(5.7) fails, and the prices are `ε`-consistent; there is no weak arbitrage. -/
theorem panelB (ε : ℝ) (h : 0 < ε) : ∃ P : Panel, Strikes P ε ∧
    C54 P ε 2 ∧ C55 P ε 2 ∧ C56 P ε 2 ∧ ¬ C57 P ε 2 ∧ Consistent P ε ∧ ¬ WeakArb P ε := by
  refine ⟨pB ε h, ?_, pB_54 h, pB_55 h, pB_56 h, pB_57 h, pB_consistent h, ?_⟩
  · intro t i _ _ _ _
    simp only [pB, div_one]
    split_ifs <;> linarith
  · intro H
    obtain ⟨Φ, hs, hc, _, ω, _, hl⟩ := H.2 (mB ε h)
    have := pB_value h Φ hs
    have hl' : 0 < Φ.liq (pB ε h) (fun _ => (5 * ε, 5 * ε, 5 * ε)) := hl
    linarith

/-- The second sentence of Conjecture 5.4 is false at every spread bound `ε > 0`, both with the bid
that the contract gives and with the bid as printed. -/
theorem weak_clause_false (ε : ℝ) (h : 0 < ε) : ¬ WeakClause ε (-2) ∧ ¬ WeakClause ε 2 := by
  constructor
  · intro H
    obtain ⟨P, a, _, b, c, d, e, _, f⟩ := panelA ε h
    exact f (H P a b c d e)
  · intro H
    obtain ⟨P, a, b, c, d, e, _, f⟩ := panelB ε h
    exact f (H P a b c d e)

end GG

#print axioms GG.panelA
#print axioms GG.panelB
#print axioms GG.weak_clause_false
