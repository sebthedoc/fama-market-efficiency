import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-!
Fire sale games of Bertschinger, Hoefer, Krogmann, Lenzner, Schuldenzucker and Wilhelmi
(arXiv 2206.14429v3, Section 2.1), and two games in which the best-response function is not
continuous from below and in which sequential best-response dynamics converge to a state
that is not an equilibrium.
-/

open Filter Topology

namespace FireSale

/-- The data of a game: agents `N`, liquid assets `M`. -/
structure Game (N M : Type) where
  /-- illiquid assets of each agent -/
  aI : N → ℝ
  /-- liabilities of each agent -/
  l : N → ℝ
  /-- holding of asset `j` by agent `i` before any sale -/
  x : N → M → ℝ
  /-- price of asset `j` as a function of the amount that has not been sold -/
  p : M → ℝ → ℝ
  /-- implementation shortfall: share of a sale that is paid at the price after the sales -/
  α : ℝ
  /-- largest leverage allowed -/
  lam : ℝ

variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M]

/-- The conditions of the paper on the data. (The price before sales is `p j 1`.) -/
structure Game.Valid (g : Game N M) : Prop where
  aI_pos : ∀ i, 0 < g.aI i
  l_nonneg : ∀ i, 0 ≤ g.l i
  x_mem : ∀ i j, g.x i j ∈ Set.Icc (0 : ℝ) 1
  x_sum : ∀ j, ∑ i, g.x i j = 1
  p_zero : ∀ j, g.p j 0 = 0
  p_cont : ∀ j, ContinuousOn (g.p j) (Set.Icc 0 1)
  p_mono : ∀ j, StrictMonoOn (g.p j) (Set.Icc 0 1)
  α_mem : g.α ∈ Set.Icc (0 : ℝ) 1
  lam_gt : 1 < g.lam

/-- Amount of asset `j` that has not been sold when agent `i` keeps the share `y i`. -/
def Game.kept (g : Game N M) (y : N → ℝ) (j : M) : ℝ := ∑ i, y i * g.x i j

/-- Price of asset `j` after the sales. -/
def Game.price (g : Game N M) (y : N → ℝ) (j : M) : ℝ := g.p j (g.kept y j)

/-- Value of the remaining asset holdings of agent `i`: `a_i(y)`. -/
def Game.assets (g : Game N M) (y : N → ℝ) (i : N) : ℝ :=
  g.aI i + y i * ∑ j, g.x i j * g.price y j

/-- Revenue of agent `i` from her sales: `Δ_i(y)`. -/
def Game.revenue (g : Game N M) (y : N → ℝ) (i : N) : ℝ :=
  (1 - y i) * ∑ j, g.x i j * ((1 - g.α) * g.p j 1 + g.α * g.price y j)

/-- Equity `e_i(y)`. -/
def Game.equity (g : Game N M) (y : N → ℝ) (i : N) : ℝ :=
  g.assets y i + g.revenue y i - g.l i

/-- Positive equity, and leverage (assets over equity) at most `lam`. -/
def Game.Allowed (g : Game N M) (y : N → ℝ) (i : N) : Prop :=
  0 < g.equity y i ∧ g.assets y i / g.equity y i ≤ g.lam

open Classical in
/-- Utility `u_i(y)`: minus infinity if the agent keeps something and is not allowed to,
otherwise her equity. -/
noncomputable def Game.utility (g : Game N M) (y : N → ℝ) (i : N) : EReal :=
  if y i ≠ 0 ∧ ¬ g.Allowed y i then ⊥ else ((g.equity y i : ℝ) : EReal)

/-- `r` is the value `Φ_i(y)` of the best-response function: it maximises the utility of agent
`i` over `[0,1]` when the others play `y`, and it is the largest maximiser (tie rule of the
paper). -/
def Game.BestResponse (g : Game N M) (y : N → ℝ) (i : N) (r : ℝ) : Prop :=
  r ∈ Set.Icc (0 : ℝ) 1 ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1,
    g.utility (Function.update y i s) i ≤ g.utility (Function.update y i r) i) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1,
    g.utility (Function.update y i s) i = g.utility (Function.update y i r) i → s ≤ r)

/-- Nash equilibrium. -/
def Game.Nash (g : Game N M) (y : N → ℝ) : Prop :=
  ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, g.utility (Function.update y i s) i ≤ g.utility y i

/-- The best-response function of agent `i` is not continuous from below: along some rising
sequence of states in `[0,1]^N` with a limit, the best responses do not tend to the best
response at the limit. -/
def Game.NotContinuousFromBelow (g : Game N M) (i : N) : Prop :=
  ∃ (z : ℕ → N → ℝ) (w : N → ℝ) (r : ℕ → ℝ) (r' : ℝ),
    (∀ t k, z t k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k, w k ∈ Set.Icc (0 : ℝ) 1) ∧
    Monotone z ∧ Tendsto z atTop (𝓝 w) ∧
    (∀ t, g.BestResponse (z t) i (r t)) ∧ g.BestResponse w i r' ∧ ¬ Tendsto r atTop (𝓝 r')

/-- Sequential best-response dynamics: in step `t` only agent `mover t` moves, and she moves to
her best response. -/
def Game.SequentialDynamics (g : Game N M) (mover : ℕ → N) (s : ℕ → N → ℝ) : Prop :=
  ∀ t, g.BestResponse (s t) (mover t) (s (t + 1) (mover t)) ∧
    ∀ k, k ≠ mover t → s (t + 1) k = s t k

/-- Two agents move in turn, both want to increase their strategies at the start, the states
converge, and the limit is not an equilibrium. -/
def Game.DynamicsMissEquilibrium {M : Type} [Fintype M] (g : Game (Fin 2) M) : Prop :=
  ∃ (s : ℕ → Fin 2 → ℝ) (w : Fin 2 → ℝ),
    (∀ t k, s t k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i, ∃ r, g.BestResponse (s 0) i r ∧ s 0 i < r) ∧
    g.SequentialDynamics (fun t => if t % 2 = 0 then 0 else 1) s ∧
    Tendsto s atTop (𝓝 w) ∧ ¬ g.Nash w

/-! ### A criterion for best responses -/

lemma bestResponse_of (g : Game N M) (y : N → ℝ) (i : N) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hA : g.Allowed (Function.update y i r) i)
    (h0 : g.equity (Function.update y i 0) i ≤ g.equity (Function.update y i r) i)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, g.Allowed (Function.update y i s) i →
      s ≤ r ∧ g.equity (Function.update y i s) i ≤ g.equity (Function.update y i r) i) :
    g.BestResponse y i r := by
  have hur : g.utility (Function.update y i r) i
      = ((g.equity (Function.update y i r) i : ℝ) : EReal) := by
    unfold Game.utility
    rw [ite_eq_right]
    exact fun hh => hh.2 hA
  have key : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      g.utility (Function.update y i s) i ≤ g.utility (Function.update y i r) i ∧
      (g.utility (Function.update y i s) i = g.utility (Function.update y i r) i → s ≤ r) := by
    intro s hs
    rw [hur]
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨?_, fun _ => hr.1⟩
      unfold Game.utility
      rw [ite_eq_right (by simp)]
      exact EReal.coe_le_coe_iff.mpr h0
    · by_cases hAs : g.Allowed (Function.update y i s) i
      · refine ⟨?_, fun _ => (h s hs hAs).1⟩
        unfold Game.utility
        rw [ite_eq_right (fun hh => hh.2 hAs)]
        exact EReal.coe_le_coe_iff.mpr (h s hs hAs).2
      · unfold Game.utility
        rw [ite_eq_left ⟨by simpa using hs0, hAs⟩]
        exact ⟨bot_le, fun hh => absurd hh.symm (EReal.coe_ne_bot _)⟩
  exact ⟨hr, fun s hs => (key s hs).1, fun s hs => (key s hs).2⟩

/-! ### Two agents who hold half of one asset each -/

/-- Both agents alike, each holding half of the only asset. -/
noncomputable def twin (a l α lam : ℝ) (p : ℝ → ℝ) : Game (Fin 2) (Fin 1) where
  aI := fun _ => a
  l := fun _ => l
  x := fun _ _ => 1 / 2
  p := fun _ => p
  α := α
  lam := lam

lemma twin_assets (a l α lam : ℝ) (p : ℝ → ℝ) (y : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) :
    (twin a l α lam p).assets (Function.update y i s) i
      = a + s * (1 / 2 * p ((s + y (1 - i)) / 2)) := by
  fin_cases i <;>
  simp [Game.assets, Game.price, Game.kept, twin, Fin.sum_univ_two] <;> left <;> congr 1 <;> ring

lemma twin_equity (a l α lam : ℝ) (p : ℝ → ℝ) (y : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) :
    (twin a l α lam p).equity (Function.update y i s) i
      = a + s * (1 / 2 * p ((s + y (1 - i)) / 2))
        + (1 - s) * (1 / 2 * ((1 - α) * p 1 + α * p ((s + y (1 - i)) / 2))) - l := by
  have h : (twin a l α lam p).revenue (Function.update y i s) i
      = (1 - s) * (1 / 2 * ((1 - α) * p 1 + α * p ((s + y (1 - i)) / 2))) := by
    have e1 : (s * 2⁻¹ + y 1 * 2⁻¹) = (s + y 1) / 2 := by ring
    have e2 : (y 0 * 2⁻¹ + s * 2⁻¹) = (s + y 0) / 2 := by ring
    fin_cases i
    · simp [Game.revenue, Game.price, Game.kept, twin, Fin.sum_univ_two, e1]
    · simp [Game.revenue, Game.price, Game.kept, twin, Fin.sum_univ_two, e2]
  rw [Game.equity, twin_assets, h]
  rfl

/-- The best response climbs along `3/10 + 2z/3` while the other keeps `z < 9/10`, and is `1`
at `z = 9/10`, where keeping `1` is strictly better than keeping `9/10`. -/
def Jumps (g : Game (Fin 2) (Fin 1)) : Prop :=
  (∀ (y : Fin 2 → ℝ) (i : Fin 2), 87 / 100 ≤ y (1 - i) → y (1 - i) < 9 / 10 →
    g.BestResponse y i (3 / 10 + 2 / 3 * y (1 - i))) ∧
  (∀ (y : Fin 2 → ℝ) (i : Fin 2), y (1 - i) = 9 / 10 → g.BestResponse y i 1) ∧
  (∀ (y : Fin 2 → ℝ) (i : Fin 2), y (1 - i) = 9 / 10 →
    g.utility (Function.update y i (9 / 10)) i < g.utility (Function.update y i 1) i)

/-- The numbers `9/10 - (3/100) (2/3)^k`. -/
noncomputable def c (k : ℕ) : ℝ := 9 / 10 - 3 / 100 * (2 / 3) ^ k

lemma c_succ (k : ℕ) : c (k + 1) = 3 / 10 + 2 / 3 * c k := by
  unfold c; rw [pow_succ]; ring

lemma c_ge (k : ℕ) : 87 / 100 ≤ c k := by
  have : ((2 : ℝ) / 3) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold c; linarith

lemma c_lt (k : ℕ) : c k < 9 / 10 := by
  have : (0 : ℝ) < (2 / 3) ^ k := by positivity
  unfold c; linarith

lemma c_mem (k : ℕ) : c k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [c_ge k], by linarith [c_lt k]⟩

lemma c_mono : Monotone c := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [c_succ]; linarith [c_lt k]

lemma c_tendsto : Tendsto c atTop (𝓝 (9 / 10)) := by
  have h : Tendsto (fun k : ℕ => ((2 : ℝ) / 3) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := (h.const_mul (3 / 100)).const_sub (9 / 10)
  have h3 : Tendsto (fun k : ℕ => (9 : ℝ) / 10 - 3 / 100 * (2 / 3) ^ k) atTop (𝓝 (9 / 10)) := by
    simpa using this
  exact h3

lemma notContinuous_of_jumps {g : Game (Fin 2) (Fin 1)} (hg : Jumps g) (i : Fin 2) :
    g.NotContinuousFromBelow i := by
  refine ⟨fun t _ => c t, fun _ => 9 / 10, fun t => c (t + 1), 1, fun t _ => c_mem t,
    fun _ => by norm_num, fun a b hab _ => c_mono hab, ?_, ?_, hg.2.1 _ i rfl, ?_⟩
  · exact tendsto_pi_nhds.mpr fun _ => c_tendsto
  · intro t
    show g.BestResponse _ i (c (t + 1))
    rw [c_succ]
    exact hg.1 (fun _ => c t) i (c_ge t) (c_lt t)
  · intro h
    have h2 : Tendsto (fun t => c (t + 1)) atTop (𝓝 (9 / 10)) :=
      c_tendsto.comp (tendsto_add_atTop_nat 1)
    have := tendsto_nhds_unique h h2
    norm_num at this

/-- The path: whoever moved last holds `c t`, the other `c (t-1)`. -/
noncomputable def path (t : ℕ) (k : Fin 2) : ℝ :=
  if k = (if t % 2 = 0 then 0 else 1) then c (t - 1) else c t

lemma path_tendsto : Tendsto path atTop (𝓝 fun _ => 9 / 10) := by
  refine tendsto_pi_nhds.mpr fun k => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (c_tendsto.comp (tendsto_sub_atTop_nat 1)) c_tendsto ?_ ?_
  · intro t
    simp only [path, Function.comp]
    split_ifs <;> first | exact le_rfl | exact c_mono (Nat.sub_le t 1)
  · intro t
    simp only [path]
    split_ifs <;> first | exact le_rfl | exact c_mono (Nat.sub_le t 1)

lemma dynamics_of_jumps {g : Game (Fin 2) (Fin 1)} (hg : Jumps g) :
    g.DynamicsMissEquilibrium := by
  refine ⟨path, fun _ => 9 / 10, ?_, ?_, ?_, path_tendsto, ?_⟩
  · intro t k
    unfold path
    split_ifs <;> exact c_mem _
  · intro i
    have h0 : ∀ k, path 0 k = c 0 := by intro k; simp [path]
    refine ⟨c 1, ?_, ?_⟩
    · rw [show c 1 = c (0 + 1) from rfl, c_succ, ← h0 (1 - i)]
      exact hg.1 _ i (by rw [h0]; exact c_ge 0) (by rw [h0]; exact c_lt 0)
    · rw [h0]; norm_num [c]
  · intro t
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have ht' : (t + 1) % 2 = 1 := by omega
      have a1 : path t 1 = c t := by simp [path, ht]
      have a2 : path (t + 1) 0 = c (t + 1) := by simp [path, ht']
      have a3 : path (t + 1) 1 = c t := by simp [path, ht']
      simp only [ht, ite_true]
      refine ⟨?_, ?_⟩
      · have := hg.1 (path t) 0 (by simpa [a1] using c_ge t) (by simpa [a1] using c_lt t)
        rw [a2, c_succ]
        simpa [a1] using this
      · intro k hk
        fin_cases k
        · exact absurd rfl hk
        · show path (t + 1) 1 = path t 1
          rw [a1, a3]
    · have ht' : (t + 1) % 2 = 0 := by omega
      have a1 : path t 0 = c t := by simp [path, ht]
      have a2 : path (t + 1) 1 = c (t + 1) := by simp [path, ht']
      have a3 : path (t + 1) 0 = c t := by simp [path, ht']
      simp only [ht, one_ne_zero, ite_false]
      refine ⟨?_, ?_⟩
      · have := hg.1 (path t) 1 (by simpa [a1] using c_ge t) (by simpa [a1] using c_lt t)
        rw [a2, c_succ]
        simpa [a1] using this
      · intro k hk
        fin_cases k
        · show path (t + 1) 0 = path t 0
          rw [a1, a3]
        · exact absurd rfl hk
  · intro hN
    have h1 := (hN 0).2 1 (by norm_num)
    have h2 := hg.2.2 (fun _ => 9 / 10) 0 rfl
    have e : Function.update (fun _ : Fin 2 => (9 / 10 : ℝ)) 0 (9 / 10) = fun _ => 9 / 10 :=
      Function.update_eq_self 0 _
    rw [e] at h2
    exact absurd h1 (not_le.mpr h2)

lemma utility_lt (g : Game N M) (y : N → ℝ) (i : N) (s r : ℝ)
    (hA : g.Allowed (Function.update y i r) i)
    (h : g.equity (Function.update y i s) i < g.equity (Function.update y i r) i) :
    g.utility (Function.update y i s) i < g.utility (Function.update y i r) i := by
  have hur : g.utility (Function.update y i r) i
      = ((g.equity (Function.update y i r) i : ℝ) : EReal) := by
    unfold Game.utility
    rw [ite_eq_right]
    exact fun hh => hh.2 hA
  rw [hur]
  unfold Game.utility
  split_ifs
  · exact EReal.bot_lt_coe _
  · exact EReal.coe_lt_coe_iff.mpr h

/-! ### First game: `α = 1/2`, convex price -/

/-- A convex price, piecewise linear with three pieces. -/
noncomputable def pA (X : ℝ) : ℝ := max (1 / 5 * X) (max (4 / 5 * X - 3 / 50) (24 / 5 * X - 19 / 5))

lemma pA_strictMono : StrictMono pA := by
  intro a b h
  exact max_lt_max (by linarith) (max_lt_max (by linarith) (by linarith))

lemma pA_continuous : Continuous pA := by unfold pA; fun_prop

lemma pA_convex : ConvexOn ℝ (Set.Icc 0 1) pA := by
  have h : ∀ m b : ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun X => m * X - b) := by
    intro m b
    refine ⟨convex_Icc 0 1, fun x _ y _ s t _ _ hst => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    have : t = 1 - s := by linarith
    subst this; ring
  have h1 := h (1 / 5) 0
  simp only [sub_zero] at h1
  exact h1.sup ((h (4 / 5) (3 / 50)).sup (h (24 / 5) (19 / 5)))

lemma pA_one : pA 1 = 1 := by unfold pA; norm_num

lemma pA_zero : pA 0 = 0 := by unfold pA; norm_num

lemma pA_flat {X : ℝ} (h1 : 1 / 10 ≤ X) (h2 : X ≤ 9 / 10) : pA X = 4 / 5 * X - 3 / 50 := by
  unfold pA
  rw [max_eq_left (by linarith : 24 / 5 * X - 19 / 5 ≤ 4 / 5 * X - 3 / 50),
    max_eq_right (by linarith)]

lemma pA_steep : pA (19 / 20) = 19 / 25 := by unfold pA; norm_num

/-- `α = 1/2`, leverage cap `2`, illiquid assets `1`, liabilities `69/100`. -/
noncomputable def gameA : Game (Fin 2) (Fin 1) := twin 1 (69 / 100) (1 / 2) 2 pA

lemma gameA_equity (y : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) :
    gameA.equity (Function.update y i s) i
      = 14 / 25 + 1 / 4 * (pA ((s + y (1 - i)) / 2) * (1 + s) - s) := by
  rw [gameA, twin_equity, pA_one]; ring

lemma gameA_allowed (y : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) :
    gameA.Allowed (Function.update y i s) i ↔
      0 < gameA.equity (Function.update y i s) i ∧
        s - 6 / 25 ≤ pA ((s + y (1 - i)) / 2) := by
  unfold Game.Allowed
  refine and_congr_right fun he => ?_
  rw [div_le_iff₀ he, gameA_equity]
  rw [gameA, twin_assets]
  show 1 + s * (1 / 2 * pA ((s + y (1 - i)) / 2)) ≤ 2 * _ ↔ _
  constructor <;> intro h <;> nlinarith [h]

lemma gameA_jumps : Jumps gameA := by
  refine ⟨?_, ?_, ?_⟩
  · intro y i h1 h2
    set z := y (1 - i) with hz
    have hf : pA ((3 / 10 + 2 / 3 * z + z) / 2) = 4 / 5 * ((3 / 10 + 2 / 3 * z + z) / 2) - 3 / 50 :=
      pA_flat (by linarith) (by linarith)
    have hle : ∀ s : ℝ, 0 ≤ s → s ≤ 3 / 10 + 2 / 3 * z →
        gameA.equity (Function.update y i s) i
          ≤ gameA.equity (Function.update y i (3 / 10 + 2 / 3 * z)) i := by
      intro s hs hs'
      rw [gameA_equity, gameA_equity, ← hz, hf,
        pA_flat (X := (s + z) / 2) (by linarith) (by linarith)]
      have := mul_nonneg (sub_nonneg.mpr hs')
        (by linarith : (0 : ℝ) ≤ 2 / 5 * (3 / 10 + 2 / 3 * z + s + z) - 33 / 50)
      nlinarith [this]
    refine bestResponse_of _ _ _ _ ⟨by linarith, by linarith⟩ ?_ (hle 0 le_rfl (by linarith)) ?_
    · rw [gameA_allowed, gameA_equity, ← hz, hf]
      constructor
      · nlinarith
      · linarith
    · intro s hs hA
      have hA2 := ((gameA_allowed y i s).mp hA).2
      rw [← hz] at hA2
      have hs' : s ≤ 3 / 10 + 2 / 3 * z := by
        unfold pA at hA2
        rcases le_max_iff.mp hA2 with h | h
        · linarith [hs.1]
        · rcases le_max_iff.mp h with h | h
          · linarith
          · linarith [hs.2]
      exact ⟨hs', hle s hs.1 hs'⟩
  · intro y i h
    have hX : pA ((1 + y (1 - i)) / 2) = 19 / 25 := by
      rw [h, show ((1 : ℝ) + 9 / 10) / 2 = 19 / 20 by norm_num, pA_steep]
    have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, gameA.equity (Function.update y i s) i
          ≤ gameA.equity (Function.update y i 1) i := by
      intro s hs
      rw [gameA_equity, gameA_equity, hX, h]
      have : pA ((s + 9 / 10) / 2) ≤ (s + 13 / 25) / (1 + s) := by
        rw [le_div_iff₀ (by linarith [hs.1])]
        have h1 := hs.1
        have h2 := hs.2
        unfold pA
        rw [max_mul_of_nonneg _ _ (by linarith), max_mul_of_nonneg _ _ (by linarith)]
        refine max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))
      rw [le_div_iff₀ (by linarith [hs.1])] at this
      linarith
    refine bestResponse_of _ _ _ _ (by norm_num) ?_ (hle 0 (by norm_num)) ?_
    · rw [gameA_allowed, gameA_equity, hX]; norm_num
    · exact fun s hs _ => ⟨hs.2, hle s hs⟩
  · intro y i h
    have hX : pA ((1 + y (1 - i)) / 2) = 19 / 25 := by
      rw [h, show ((1 : ℝ) + 9 / 10) / 2 = 19 / 20 by norm_num, pA_steep]
    refine utility_lt _ _ _ _ _ ?_ ?_
    · rw [gameA_allowed, gameA_equity, hX]; norm_num
    · rw [gameA_equity, gameA_equity, hX, h, pA_flat (by norm_num) (by norm_num)]; norm_num

lemma twin_valid {a l α lam : ℝ} {p : ℝ → ℝ} (ha : 0 < a) (hl : 0 ≤ l)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hlam : 1 < lam) (h0 : p 0 = 0)
    (hc : ContinuousOn p (Set.Icc 0 1)) (hm : StrictMonoOn p (Set.Icc 0 1)) :
    (twin a l α lam p).Valid where
  aI_pos := fun _ => ha
  l_nonneg := fun _ => hl
  x_mem := fun _ _ => by simp only [twin]; norm_num
  x_sum := fun _ => by simp only [twin, Fin.sum_univ_two]; norm_num
  p_zero := fun _ => h0
  p_cont := fun _ => hc
  p_mono := fun _ => hm
  α_mem := hα
  lam_gt := hlam

lemma gameA_valid : gameA.Valid :=
  twin_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num) pA_zero
    pA_continuous.continuousOn (pA_strictMono.strictMonoOn _)

/-! ### Second game: `α = 1`, increasing price -/

/-- An increasing continuous price on `[0,1]`. -/
noncomputable def pB (X : ℝ) : ℝ := max (min (2 * X) (40 / (81 - 40 * X))) (4 * X - 14 / 5)

lemma pB_mono : StrictMonoOn pB (Set.Icc 0 1) := by
  intro a ha b hb h
  refine max_lt_max (min_lt_min (by linarith) ?_) (by linarith)
  exact div_lt_div_of_pos_left (by norm_num) (by linarith [hb.2]) (by linarith)

lemma pB_cont : ContinuousOn pB (Set.Icc 0 1) := by
  have hd : Continuous (fun X : ℝ => 81 - 40 * X) := by fun_prop
  have hne : ∀ X ∈ Set.Icc (0 : ℝ) 1, (81 - 40 * X : ℝ) ≠ 0 := by
    intro X hX
    have := hX.2
    exact ne_of_gt (by linarith)
  have hn : ContinuousOn (fun _ : ℝ => (40 : ℝ)) (Set.Icc 0 1) := continuousOn_const
  have h : ContinuousOn (fun X : ℝ => (40 : ℝ) / (81 - 40 * X)) (Set.Icc 0 1) :=
    hn.div hd.continuousOn hne
  have h2 : ContinuousOn (fun X : ℝ => 2 * X) (Set.Icc 0 1) := by fun_prop
  have h3 : ContinuousOn (fun X : ℝ => 4 * X - 14 / 5) (Set.Icc 0 1) := by fun_prop
  exact (h2.inf h).sup h3

lemma pB_zero : pB 0 = 0 := by unfold pB; norm_num

lemma pB_steep : pB (19 / 20) = 1 := by unfold pB; norm_num

lemma pB_flat {X : ℝ} (h1 : 1 / 2 ≤ X) (h2 : X ≤ 9 / 10) : pB X = 40 / (81 - 40 * X) := by
  have hp : (0 : ℝ) < 81 - 40 * X := by linarith
  unfold pB
  rw [min_eq_right, max_eq_left]
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

/-- `α = 1`, leverage cap `9/5`, illiquid assets `4`, liabilities `2`. -/
noncomputable def gameB : Game (Fin 2) (Fin 1) := twin 4 2 1 (9 / 5) pB

lemma gameB_equity (y : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) :
    gameB.equity (Function.update y i s) i = 2 + 1 / 2 * pB ((s + y (1 - i)) / 2) := by
  rw [gameB, twin_equity]; ring

lemma gameB_allowed (y : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) :
    gameB.Allowed (Function.update y i s) i ↔
      0 < gameB.equity (Function.update y i s) i ∧
        4 / 5 ≤ pB ((s + y (1 - i)) / 2) * (9 / 5 - s) := by
  unfold Game.Allowed
  refine and_congr_right fun he => ?_
  rw [div_le_iff₀ he, gameB_equity]
  rw [gameB, twin_assets]
  show 4 + s * (1 / 2 * pB ((s + y (1 - i)) / 2)) ≤ 9 / 5 * _ ↔ _
  constructor <;> intro h <;> nlinarith [h]

lemma gameB_le (y : Fin 2 → ℝ) (i : Fin 2) (hz : y (1 - i) ∈ Set.Icc (0 : ℝ) 1) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ 1) :
    gameB.equity (Function.update y i s) i ≤ gameB.equity (Function.update y i r) i := by
  rw [gameB_equity, gameB_equity]
  have := pB_mono.monotoneOn (a := (s + y (1 - i)) / 2) (b := (r + y (1 - i)) / 2)
    ⟨by linarith [hz.1], by linarith [hz.2]⟩ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    (by linarith)
  linarith

lemma gameB_jumps : Jumps gameB := by
  refine ⟨?_, ?_, ?_⟩
  · intro y i h1 h2
    have hzm : y (1 - i) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    set z := y (1 - i) with hz
    have hf : pB ((3 / 10 + 2 / 3 * z + z) / 2)
        = 40 / (81 - 40 * ((3 / 10 + 2 / 3 * z + z) / 2)) := pB_flat (by linarith) (by linarith)
    refine bestResponse_of _ _ _ _ ⟨by linarith, by linarith⟩ ?_
      (gameB_le y i hzm le_rfl (by linarith) (by linarith)) ?_
    · rw [gameB_allowed, gameB_equity, ← hz, hf]
      have hp : (0 : ℝ) < 81 - 40 * ((3 / 10 + 2 / 3 * z + z) / 2) := by linarith
      constructor
      · positivity
      · rw [div_mul_eq_mul_div, le_div_iff₀ hp]; linarith
    · intro s hs hA
      have hA2 := ((gameB_allowed y i s).mp hA).2
      rw [← hz] at hA2
      have hs' : s ≤ 3 / 10 + 2 / 3 * z := by
        have hq : (0 : ℝ) < 9 / 5 - s := by linarith [hs.2]
        have hp : (0 : ℝ) < 81 - 40 * ((s + z) / 2) := by linarith [hs.2]
        unfold pB at hA2
        rw [max_mul_of_nonneg _ _ hq.le] at hA2
        rcases le_max_iff.mp hA2 with h | h
        · have h' := h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le)
          rw [div_mul_eq_mul_div, le_div_iff₀ hp] at h'
          linarith
        · exfalso
          have h3 : (4 * ((s + z) / 2) - 14 / 5) * (9 / 5 - s) < (2 * s - 1) * (9 / 5 - s) :=
            mul_lt_mul_of_pos_right (by linarith) hq
          nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.2] : (0 : ℝ) ≤ 13 / 5 - 2 * s)]
      exact ⟨hs', gameB_le y i hzm hs.1 hs' (by linarith)⟩
  · intro y i h
    have hX : pB ((1 + y (1 - i)) / 2) = 1 := by
      rw [h, show ((1 : ℝ) + 9 / 10) / 2 = 19 / 20 by norm_num, pB_steep]
    have hzm : y (1 - i) ∈ Set.Icc (0 : ℝ) 1 := by rw [h]; norm_num
    refine bestResponse_of _ _ _ _ (by norm_num) ?_
      (gameB_le y i hzm le_rfl (by norm_num) le_rfl) ?_
    · rw [gameB_allowed, gameB_equity, hX]; norm_num
    · exact fun s hs _ => ⟨hs.2, gameB_le y i hzm hs.1 hs.2 le_rfl⟩
  · intro y i h
    have hX : pB ((1 + y (1 - i)) / 2) = 1 := by
      rw [h, show ((1 : ℝ) + 9 / 10) / 2 = 19 / 20 by norm_num, pB_steep]
    refine utility_lt _ _ _ _ _ ?_ ?_
    · rw [gameB_allowed, gameB_equity, hX]; norm_num
    · rw [gameB_equity, gameB_equity, hX, h, pB_flat (by norm_num) (by norm_num)]; norm_num

lemma gameB_valid : gameB.Valid :=
  twin_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB_zero pB_cont pB_mono

/-- **The conjecture.** (1) There is a fire sale game with two agents, `α = 1` and increasing
prices, and (2) there is one with two agents, `α ∈ (0,1)` and convex prices, in which the
best-response function of each agent is not continuous from below, and in which sequential
best-response dynamics, started where both agents want to increase their strategies, converge to
a state that is not an equilibrium. -/
theorem fire_sale_conjecture :
    (∃ g : Game (Fin 2) (Fin 1), g.Valid ∧ g.α = 1 ∧
      (∀ i, g.NotContinuousFromBelow i) ∧ g.DynamicsMissEquilibrium) ∧
    (∃ g : Game (Fin 2) (Fin 1), g.Valid ∧ g.α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ j, ConvexOn ℝ (Set.Icc 0 1) (g.p j)) ∧
      (∀ i, g.NotContinuousFromBelow i) ∧ g.DynamicsMissEquilibrium) :=
  ⟨⟨gameB, gameB_valid, rfl, notContinuous_of_jumps gameB_jumps, dynamics_of_jumps gameB_jumps⟩,
    ⟨gameA, gameA_valid, by show (1 / 2 : ℝ) ∈ _; norm_num, fun _ => pA_convex,
      notContinuous_of_jumps gameA_jumps, dynamics_of_jumps gameA_jumps⟩⟩

end FireSale

#print axioms FireSale.fire_sale_conjecture
