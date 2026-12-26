import Mathlib

/-!
# Expected potential and connectivity in log-linear learning

Y. Zhang and M. M. Vasconcelos, *Rationality and connectivity in stochastic learning for
networked coordination games*, arXiv:2309.16931v1 (2023), end of Section VI (p. 7), conjecture
that for `K ≤ N/(2θ) - 1` the expected potential `E_{μ_K}[Φ̂]` is an increasing function of the
degree `K`.

The answer here is no. Take any `K`-regular graph and any `L`-regular graph on the same agents,
with `K < L ≤ N/(2θ)` and `θ > 0`. Then the expected potential is strictly smaller at `L` than
at `K` for every sufficiently small `β ≥ 0` (`phiHat_decreases_near_zero`) and for every
`β > 2^N / ((L - K) θ)` (`phiHat_decreases_large`). For large `β` the same holds for the
potential `Φ` with its constant and for the sum of the utilities (`phi_decreases_large`,
`reward_decreases_large`). `conjecture_false` is the negation of the printed sentence.
-/

open Finset

namespace ExpectedPotential

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Definitions -/

/-- The action of agent `i` as a real number, `0` or `1`. -/
def act (a : V → Bool) (i : V) : ℝ := if a i then 1 else 0

/-- `∑ a_i`, the number of agents who play `1`. -/
def actives (a : V → Bool) : ℝ := ∑ i, act a i

/-- `aᵀ A a` for the adjacency matrix `A` of `G`. -/
def links (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → Bool) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then act a i * act a j else 0

/-- The potential without its constant, eq. (46): `Φ̂(a) = -(Kθ/N) ∑ a_i + aᵀAa/(2K)`. -/
noncomputable def phiHat (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (θ : ℝ)
    (a : V → Bool) : ℝ :=
  -(K * θ / Fintype.card V) * actives a + links G a / (2 * K)

/-- The potential, eq. (22): `Φ(a) = Kθ/2 + Φ̂(a)`. -/
noncomputable def phi (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (θ : ℝ)
    (a : V → Bool) : ℝ :=
  θ * K / 2 + phiHat G K θ a

/-- The utility of agent `i`, eq. (4), in a graph of degree `K`. -/
noncomputable def utility (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (θ : ℝ)
    (a : V → Bool) (i : V) : ℝ :=
  act a i * (1 / K * (∑ j, if G.Adj i j then act a j else 0) - K / Fintype.card V * θ)

/-- The sum of the utilities of all agents. -/
noncomputable def reward (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (θ : ℝ)
    (a : V → Bool) : ℝ :=
  ∑ i, utility G K θ a i

/-- The stationary law of log-linear learning, eq. (41), with rationality `β`. -/
noncomputable def mu (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (θ β : ℝ)
    (a : V → Bool) : ℝ :=
  Real.exp (β * phi G K θ a) / ∑ b, Real.exp (β * phi G K θ b)

/-- The expectation of `R` under the stationary law. -/
noncomputable def expect (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (θ β : ℝ)
    (R : (V → Bool) → ℝ) : ℝ :=
  ∑ a, R a * mu G K θ β a

/-- Every agent has exactly `K` neighbours. -/
def Regular (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) : Prop :=
  ∀ i, (univ.filter (fun j => G.Adj i j)).card = K

/-! ## Elementary facts -/

lemma act_nonneg (a : V → Bool) (i : V) : 0 ≤ act a i := by unfold act; split_ifs <;> norm_num
lemma act_le_one (a : V → Bool) (i : V) : act a i ≤ 1 := by unfold act; split_ifs <;> norm_num

/-- The profile in which everybody plays `1`. -/
def ones : V → Bool := fun _ => true

lemma act_ones (i : V) : act (ones : V → Bool) i = 1 := by simp [act, ones]

lemma actives_ones : actives (ones : V → Bool) = Fintype.card V := by
  simp [actives, act_ones]

lemma actives_nonneg (a : V → Bool) : 0 ≤ actives a := sum_nonneg fun i _ => act_nonneg a i

lemma actives_le (a : V → Bool) : actives a ≤ Fintype.card V := by
  calc actives a ≤ ∑ _i : V, (1 : ℝ) := sum_le_sum fun i _ => act_le_one a i
    _ = Fintype.card V := by simp

lemma sum_adj {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} (h : Regular G K) (i : V) (c : ℝ) :
    (∑ j, if G.Adj i j then c else 0) = K * c := by
  rw [← sum_filter, sum_const, h i, nsmul_eq_mul]

lemma links_ones {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} (h : Regular G K) :
    links G ones = Fintype.card V * K := by
  simp only [links, act_ones, mul_one]
  simp [sum_adj h]

lemma links_le {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} (h : Regular G K)
    (a : V → Bool) : links G a ≤ K * actives a := by
  unfold links actives
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_adj h i (act a i)]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  · nlinarith [act_nonneg a i, act_le_one a j]
  · exact le_rfl

lemma reward_eq (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (θ : ℝ) (a : V → Bool) :
    reward G K θ a = links G a / K - K * θ / Fintype.card V * actives a := by
  have h : ∀ i, utility G K θ a i =
      (∑ j, if G.Adj i j then act a i * act a j else 0) / K
        - K * θ / Fintype.card V * act a i := fun i => by
    have : (∑ j, if G.Adj i j then act a i * act a j else 0) =
        act a i * ∑ j, if G.Adj i j then act a j else 0 := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
    unfold utility; rw [this]; ring
  unfold reward links actives
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, ← sum_div, ← mul_sum]

lemma partition_pos (F : (V → Bool) → ℝ) (β : ℝ) : 0 < ∑ b, Real.exp (β * F b) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

lemma mu_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (θ β : ℝ) (a : V → Bool) :
    0 ≤ mu G K θ β a :=
  div_nonneg (Real.exp_pos _).le (partition_pos _ _).le

lemma mu_sum (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (θ β : ℝ) :
    ∑ a, mu G K θ β a = 1 := by
  unfold mu; rw [← sum_div]; exact div_self (partition_pos _ _).ne'

lemma expect_le {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} {θ β : ℝ}
    {R : (V → Bool) → ℝ} {M : ℝ} (h : ∀ a, R a ≤ M) : expect G K θ β R ≤ M := by
  calc expect G K θ β R ≤ ∑ a, M * mu G K θ β a :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a) (mu_nonneg _ _ _ _ _)
    _ = M := by rw [← mul_sum, mu_sum, mul_one]

/-- If `ones` maximises the potential, and the loss in `R` is at most `C` times the loss in
potential, then the expected loss in `R` is at most `C 2^N / β`. -/
lemma expect_ge {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} {θ β C : ℝ}
    {R : (V → Bool) → ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    (hmax : ∀ a, phiHat G K θ a ≤ phiHat G K θ ones)
    (hR : ∀ a, R ones - R a ≤ C * (phiHat G K θ ones - phiHat G K θ a)) :
    R ones - C * 2 ^ Fintype.card V / β ≤ expect G K θ β R := by
  have hZ := partition_pos (phi G K θ) β
  have hterm : ∀ a, (R ones - R a) * mu G K θ β a ≤ C / β := fun a => by
    set g := phiHat G K θ ones - phiHat G K θ a with hg
    have hg0 : 0 ≤ g := sub_nonneg.mpr (hmax a)
    have h1 : mu G K θ β a ≤ Real.exp (-(β * g)) := by
      unfold mu
      rw [div_le_iff₀ hZ]
      have h2 : Real.exp (β * phi G K θ ones) ≤ ∑ b, Real.exp (β * phi G K θ b) :=
        single_le_sum (f := fun b => Real.exp (β * phi G K θ b))
          (fun _ _ => (Real.exp_pos _).le) (mem_univ _)
      calc Real.exp (β * phi G K θ a)
          = Real.exp (-(β * g)) * Real.exp (β * phi G K θ ones) := by
            rw [← Real.exp_add]; congr 1; rw [hg]; unfold phi; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have h3 : β * g * Real.exp (-(β * g)) ≤ 1 := by
      have h4 := Real.add_one_le_exp (β * g)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith
    calc (R ones - R a) * mu G K θ β a ≤ C * g * mu G K θ β a :=
          mul_le_mul_of_nonneg_right (hR a) (mu_nonneg _ _ _ _ _)
      _ ≤ C * g * Real.exp (-(β * g)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hC hg0)
      _ = C / β * (β * g * Real.exp (-(β * g))) := by field_simp
      _ ≤ C / β * 1 := mul_le_mul_of_nonneg_left h3 (div_nonneg hC hβ.le)
      _ = C / β := mul_one _
  have hsum : ∑ a, (R ones - R a) * mu G K θ β a = R ones - expect G K θ β R := by
    simp only [sub_mul, sum_sub_distrib]
    rw [← mul_sum, mu_sum, mul_one]; rfl
  have hle : ∑ a, (R ones - R a) * mu G K θ β a ≤ ∑ _a : V → Bool, C / β :=
    sum_le_sum fun a _ => hterm a
  rw [hsum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool] at hle
  push_cast at hle
  have : (2 : ℝ) ^ Fintype.card V * (C / β) = C * 2 ^ Fintype.card V / β := by ring
  linarith

/-! ## The values at the profile `ones` -/

section Values

variable {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} {θ : ℝ}

lemma phiHat_ones (h : Regular G K) (hK : 0 < K) (hN : 0 < Fintype.card V) :
    phiHat G K θ ones = Fintype.card V / 2 - K * θ := by
  have h1 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have h2 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold phiHat; rw [links_ones h, actives_ones]; field_simp; ring

lemma reward_ones (h : Regular G K) (hK : 0 < K) (hN : 0 < Fintype.card V) :
    reward G K θ ones = Fintype.card V - K * θ := by
  have h1 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have h2 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [reward_eq, links_ones h, actives_ones]; field_simp

/-- `Φ̂(a) ≤ s (1/2 - Kθ/N)`, where `s` agents play `1`. -/
lemma phiHat_le (h : Regular G K) (hK : 0 < K) (a : V → Bool) :
    phiHat G K θ a ≤ actives a * (1 / 2 - K * θ / Fintype.card V) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have : links G a / (2 * K) ≤ actives a / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [links_le h a]
  unfold phiHat; linarith

lemma reward_le (h : Regular G K) (hK : 0 < K) (a : V → Bool) :
    reward G K θ a ≤ actives a * (1 - K * θ / Fintype.card V) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have : links G a / K ≤ actives a := by rw [div_le_iff₀ h1]; linarith [links_le h a]
  rw [reward_eq]; linarith

/-- For `Kθ ≤ N/2` the profile `ones` maximises the potential. -/
lemma phiHat_le_ones (h : Regular G K) (hK : 0 < K) (hN : 0 < Fintype.card V)
    (hr : K * θ ≤ Fintype.card V / 2) (a : V → Bool) :
    phiHat G K θ a ≤ phiHat G K θ ones := by
  have h2 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  have h3 : 0 ≤ 1 / 2 - K * θ / Fintype.card V := by
    rw [sub_nonneg, div_le_iff₀ h2]; linarith
  have h4 := mul_le_mul_of_nonneg_right (actives_le a) h3
  have h5 : (Fintype.card V : ℝ) * (1 / 2 - K * θ / Fintype.card V) =
      Fintype.card V / 2 - K * θ := by field_simp
  rw [phiHat_ones h hK hN]
  linarith [phiHat_le (θ := θ) h hK a]

end Values

/-! ## Large rationality -/

section Large

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {K L : ℕ} {θ : ℝ}

lemma range_mul (hθ : 0 < θ) (hr : (L : ℝ) ≤ Fintype.card V / (2 * θ)) :
    L * θ ≤ Fintype.card V / 2 := by
  rw [le_div_iff₀ (by positivity)] at hr; linarith

/-- **Large rationality, `Φ̂`.** The expected potential is strictly smaller at the larger
degree, for every pair of regular graphs and every `β > 2^N / ((L - K) θ)`. -/
theorem phiHat_decreases_large (hG : Regular G K) (hH : Regular H L) (hK : 0 < K) (hKL : K < L)
    (hN : 0 < Fintype.card V) (hθ : 0 < θ) (hr : (L : ℝ) ≤ Fintype.card V / (2 * θ))
    {β : ℝ} (hβ : 2 ^ Fintype.card V / ((L - K) * θ) < β) :
    expect H L θ β (phiHat H L θ) < expect G K θ β (phiHat G K θ) := by
  have hd : (0 : ℝ) < (L - K) * θ := mul_pos (sub_pos.mpr (by exact_mod_cast hKL)) hθ
  have hβ0 : 0 < β := lt_trans (by positivity) hβ
  have hrL := range_mul hθ hr
  have hrK : K * θ ≤ Fintype.card V / 2 := by linarith
  have h1 := expect_le (G := H) (K := L) (θ := θ) (β := β) (phiHat_le_ones hH (hK.trans hKL) hN hrL)
  have h2 := expect_ge (C := 1) hβ0 zero_le_one (phiHat_le_ones hG hK hN hrK)
    (R := phiHat G K θ) (fun a => by linarith)
  rw [phiHat_ones hH (hK.trans hKL) hN] at h1
  rw [phiHat_ones hG hK hN, one_mul] at h2
  have h3 : 2 ^ Fintype.card V / β < (L - K) * θ := by
    rw [div_lt_iff₀ hd] at hβ; rw [div_lt_iff₀ hβ0]; linarith
  linarith

lemma expect_phi (β : ℝ) :
    expect G K θ β (phi G K θ) = θ * K / 2 + expect G K θ β (phiHat G K θ) := by
  unfold expect phi
  simp only [add_mul, sum_add_distrib]
  rw [← mul_sum, mu_sum, mul_one]

/-- **Large rationality, `Φ`.** The same for the potential with its constant. -/
theorem phi_decreases_large (hG : Regular G K) (hH : Regular H L) (hK : 0 < K) (hKL : K < L)
    (hN : 0 < Fintype.card V) (hθ : 0 < θ) (hr : (L : ℝ) ≤ Fintype.card V / (2 * θ))
    {β : ℝ} (hβ : 2 * 2 ^ Fintype.card V / ((L - K) * θ) < β) :
    expect H L θ β (phi H L θ) < expect G K θ β (phi G K θ) := by
  have hd : (0 : ℝ) < (L - K) * θ := mul_pos (sub_pos.mpr (by exact_mod_cast hKL)) hθ
  have hβ0 : 0 < β := lt_trans (by positivity) hβ
  have hrL := range_mul hθ hr
  have hrK : K * θ ≤ Fintype.card V / 2 := by linarith
  have h1 := expect_le (G := H) (K := L) (θ := θ) (β := β) (phiHat_le_ones hH (hK.trans hKL) hN hrL)
  have h2 := expect_ge (C := 1) hβ0 zero_le_one (phiHat_le_ones hG hK hN hrK)
    (R := phiHat G K θ) (fun a => by linarith)
  rw [phiHat_ones hH (hK.trans hKL) hN] at h1
  rw [phiHat_ones hG hK hN, one_mul] at h2
  have h3 : 2 ^ Fintype.card V / β < (L - K) * θ / 2 := by
    rw [div_lt_iff₀ hd] at hβ; rw [div_lt_iff₀ hβ0]; linarith
  rw [expect_phi, expect_phi]
  linarith

/-- **Large rationality, sum of the utilities.** -/
theorem reward_decreases_large (hG : Regular G K) (hH : Regular H L) (hK : 0 < K) (hKL : K < L)
    (hN : 0 < Fintype.card V) (hθ : 0 < θ) (hr : (L : ℝ) ≤ Fintype.card V / (2 * θ))
    {β : ℝ} (hβ : (2 + K) * 2 ^ Fintype.card V / ((L - K) * θ) < β) :
    expect H L θ β (reward H L θ) < expect G K θ β (reward G K θ) := by
  have hKL' : (K : ℝ) + 1 ≤ L := by exact_mod_cast hKL
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hd : (0 : ℝ) < (L - K) * θ := mul_pos (by linarith) hθ
  have hβ0 : 0 < β := lt_trans (by positivity) hβ
  have hN' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  have hrL := range_mul hθ hr
  have hrK : K * θ ≤ Fintype.card V / 2 := by linarith
  have h1 : expect H L θ β (reward H L θ) ≤ Fintype.card V - L * θ := by
    refine expect_le fun a => ?_
    have h3 : 0 ≤ 1 - L * θ / Fintype.card V := by
      rw [sub_nonneg, div_le_iff₀ hN']; linarith
    have h4 := mul_le_mul_of_nonneg_right (actives_le a) h3
    have h5 : (Fintype.card V : ℝ) * (1 - L * θ / Fintype.card V) =
        Fintype.card V - L * θ := by field_simp
    linarith [reward_le (θ := θ) hH (hK.trans hKL) a]
  have h2 := expect_ge (C := 2 + K) hβ0 (by linarith) (phiHat_le_ones hG hK hN hrK)
    (R := reward G K θ) (fun a => by
      -- loss in reward = 2 (loss in potential) + (Kθ/N)(N - s); loss in potential ≥ (N - s) θ/N
      have e1 : reward G K θ a = 2 * phiHat G K θ a + K * θ / Fintype.card V * actives a := by
        rw [reward_eq]; unfold phiHat; field_simp; ring
      have e2 := phiHat_le (θ := θ) hG hK a
      rw [reward_ones hG hK hN, phiHat_ones hG hK hN, e1]
      have e3 : (Fintype.card V - actives a) * (θ / Fintype.card V) ≤
          (Fintype.card V - actives a) * (1 / 2 - K * θ / Fintype.card V) := by
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (actives_le a))
        rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hN']
        nlinarith
      have e4 : (Fintype.card V : ℝ) * (1 / 2 - K * θ / Fintype.card V) =
          Fintype.card V / 2 - K * θ := by field_simp
      have e5 : (Fintype.card V - actives a) * (θ / Fintype.card V) ≤
          Fintype.card V / 2 - K * θ - phiHat G K θ a := by linarith
      have e6 := mul_le_mul_of_nonneg_left e5 hK'.le
      have e7 : (K : ℝ) * ((Fintype.card V - actives a) * (θ / Fintype.card V)) =
          K * θ - K * θ / Fintype.card V * actives a := by field_simp
      linarith)
  rw [reward_ones hG hK hN] at h2
  have h3 : (2 + K) * 2 ^ Fintype.card V / β < (L - K) * θ := by
    rw [div_lt_iff₀ hd] at hβ; rw [div_lt_iff₀ hβ0]; linarith
  linarith

end Large

/-! ## Small rationality -/

/-- Change the action of agent `i`. -/
def flip (i : V) (a : V → Bool) : V → Bool := Function.update a i (!a i)

omit [Fintype V] in
lemma flip_invol (i : V) : Function.Involutive (flip i) := fun a => by
  unfold flip; simp

omit [Fintype V] in
lemma act_flip_same (i : V) (a : V → Bool) : act (flip i a) i = 1 - act a i := by
  unfold act flip; cases a i <;> simp

omit [Fintype V] in
lemma act_flip_ne {i j : V} (h : j ≠ i) (a : V → Bool) : act (flip i a) j = act a j := by
  unfold act flip; simp [h]

lemma sum_act (i : V) : ∑ a : V → Bool, act a i = 2 ^ Fintype.card V / 2 := by
  have h := Equiv.sum_comp (flip_invol i).toPerm (fun a : V → Bool => act a i)
  simp only [Function.Involutive.coe_toPerm, act_flip_same, sum_sub_distrib] at h
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one] at h
  push_cast at h
  linarith

lemma sum_act_mul {i j : V} (hij : j ≠ i) :
    ∑ a : V → Bool, act a i * act a j = 2 ^ Fintype.card V / 4 := by
  have h := Equiv.sum_comp (flip_invol i).toPerm (fun a : V → Bool => act a i * act a j)
  simp only [Function.Involutive.coe_toPerm, act_flip_same, act_flip_ne hij, sub_mul, one_mul,
    sum_sub_distrib] at h
  rw [sum_act] at h
  linarith

section Small

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {K L : ℕ} {θ : ℝ}

lemma sum_links (h : Regular G K) :
    ∑ a : V → Bool, links G a = Fintype.card V * K * (2 ^ Fintype.card V / 4) := by
  unfold links
  rw [sum_comm]
  have : ∀ i : V, ∑ a : V → Bool, ∑ j, (if G.Adj i j then act a i * act a j else 0) =
      K * (2 ^ Fintype.card V / 4) := fun i => by
    rw [sum_comm, ← sum_adj h i]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · exact sum_act_mul hij.ne'
    · simp
  simp only [this, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- With `β = 0` the expected potential is `N/8 - Kθ/2`. -/
lemma expect_zero (h : Regular G K) (hK : 0 < K) (hN : 0 < Fintype.card V) :
    expect G K θ 0 (phiHat G K θ) = Fintype.card V / 8 - K * θ / 2 := by
  have h1 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have h2 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h3 : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
  have hmu : ∀ a, mu G K θ 0 a = 1 / 2 ^ Fintype.card V := fun a => by
    simp [mu]
  have hact : ∑ a : V → Bool, actives a = Fintype.card V * (2 ^ Fintype.card V / 2) := by
    unfold actives; rw [sum_comm]; simp [sum_act]
  unfold expect
  simp only [hmu]
  rw [← sum_mul]
  unfold phiHat
  rw [sum_add_distrib, ← mul_sum, ← sum_div, hact, sum_links h]
  field_simp
  ring

lemma expect_continuous (R : (V → Bool) → ℝ) :
    Continuous (fun β : ℝ => expect G K θ β R) := by
  unfold expect mu
  have hZ : ∀ β : ℝ, ∑ b, Real.exp (β * phi G K θ b) ≠ 0 := fun β => (partition_pos _ β).ne'
  fun_prop (disch := assumption)

/-- **Small rationality.** For every pair of regular graphs with `K < L` and every `θ > 0`
the expected potential is strictly smaller at the larger degree for all `β` in some interval
`[0, ε)`. -/
theorem phiHat_decreases_near_zero (hG : Regular G K) (hH : Regular H L) (hK : 0 < K)
    (hKL : K < L) (hN : 0 < Fintype.card V) (hθ : 0 < θ) :
    ∃ ε > 0, ∀ β : ℝ, 0 ≤ β → β < ε →
      expect H L θ β (phiHat H L θ) < expect G K θ β (phiHat G K θ) := by
  have h0 : expect H L θ 0 (phiHat H L θ) < expect G K θ 0 (phiHat G K θ) := by
    rw [expect_zero hG hK hN, expect_zero hH (hK.trans hKL) hN]
    have : (K : ℝ) * θ < L * θ := mul_lt_mul_of_pos_right (by exact_mod_cast hKL) hθ
    linarith
  have hev := (expect_continuous (G := H) (K := L) (θ := θ) (phiHat H L θ)).continuousAt.eventually_lt
    (expect_continuous (G := G) (K := K) (θ := θ) (phiHat G K θ)).continuousAt h0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun β hβ0 hβ => hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hβ0]; exact hβ

end Small

/-! ## The conjecture -/

/-- The printed sentence in its weakest reading: only pairs of connected graphs where the
second one arises from the first by adding links, degrees `K` and `K + 1`, only `β > 0`, and
`≤` instead of `<`. -/
def Conjecture : Prop :=
  ∀ (N K : ℕ) (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj] (θ β : ℝ),
    2 ≤ K → G.Connected → H.Connected → G ≤ H → Regular G K → Regular H (K + 1) →
    0 < θ → (K : ℝ) ≤ N / (2 * θ) - 1 → 0 < β →
    expect G K θ β (phiHat G K θ) ≤ expect H (K + 1) θ β (phiHat H (K + 1) θ)

/-- **The conjecture fails for every pair of graphs and every difficulty in its range:** the
expected potential is strictly smaller at degree `K + 1` than at degree `K` both for all small
`β ≥ 0` and for all `β > 2^N / θ`. Connectedness and nesting are not needed. -/
theorem conjecture_fails_everywhere {N K : ℕ} (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] {θ : ℝ} (hK : 0 < K) (hG : Regular G K) (hH : Regular H (K + 1))
    (hN : 0 < N) (hθ : 0 < θ) (hr : (K : ℝ) ≤ N / (2 * θ) - 1) :
    (∃ ε > 0, ∀ β : ℝ, 0 ≤ β → β < ε →
      expect H (K + 1) θ β (phiHat H (K + 1) θ) < expect G K θ β (phiHat G K θ)) ∧
    (∀ β : ℝ, 2 ^ N / θ < β →
      expect H (K + 1) θ β (phiHat H (K + 1) θ) < expect G K θ β (phiHat G K θ)) := by
  have hN' : 0 < Fintype.card (Fin N) := by simpa using hN
  refine ⟨phiHat_decreases_near_zero hG hH hK (Nat.lt_succ_self K) hN' hθ, fun β hβ => ?_⟩
  refine phiHat_decreases_large hG hH hK (Nat.lt_succ_self K) hN' hθ ?_ ?_
  · rw [Fintype.card_fin]; push_cast; linarith
  · rw [Fintype.card_fin]; push_cast; simpa using hβ

/-- The conjecture is false: four agents, the cycle (`K = 2`) and the complete graph
(`K = 3`), `θ = 1/2`, `β = 33`. -/
theorem conjecture_false : ¬ Conjecture := by
  intro h
  have hG : Regular (SimpleGraph.cycleGraph 4) 2 := by unfold Regular; decide
  have hH : Regular (⊤ : SimpleGraph (Fin 4)) (2 + 1) := by unfold Regular; decide
  have hr : ((2 : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) / (2 * (1 / 2)) - 1 := by norm_num
  obtain ⟨_, h2⟩ := conjecture_fails_everywhere (SimpleGraph.cycleGraph 4) ⊤
    (by norm_num) hG hH (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hr
  have h1 := h 4 2 (SimpleGraph.cycleGraph 4) ⊤ (1 / 2) 33 le_rfl
    SimpleGraph.connected_cycleGraph_add_one SimpleGraph.connected_top le_top hG hH (by norm_num)
    hr (by norm_num)
  exact absurd h1 (not_le.mpr (h2 33 (by norm_num)))

end ExpectedPotential

#print axioms ExpectedPotential.phi_decreases_large
#print axioms ExpectedPotential.reward_decreases_large
#print axioms ExpectedPotential.conjecture_fails_everywhere
#print axioms ExpectedPotential.conjecture_false
