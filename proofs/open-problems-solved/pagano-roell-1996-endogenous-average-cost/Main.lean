import Mathlib

/-!
Pagano and Roell (1996), J. Finance 51(2), p. 597, second open question, finite laws.
One insider (types `T`, value `v`), `m` noise traders, orders in a finite set `S` of sizes `x`.
Dealer market: each order is priced alone. Transparent auction: all `m+1` orders are seen, without names.
The insider's strategy is a symmetric equilibrium strategy in each market.
Theorem: the average expected cost of a noise trader is not higher in the auction.
-/

open Finset

namespace PR

/-- The primitives: symmetric law of the value, symmetric law `f` of a noise order. -/
structure Data (T S : Type*) [Fintype T] [Fintype S] where
  v : T → ℝ
  p : T → ℝ
  nT : T → T
  nT_inv : ∀ t, nT (nT t) = t
  p_nonneg : ∀ t, 0 ≤ p t
  p_sum : ∑ t, p t = 1
  p_sym : ∀ t, p (nT t) = p t
  v_sym : ∀ t, v (nT t) = - v t
  x : S → ℝ
  nS : S → S
  nS_inv : ∀ s, nS (nS s) = s
  x_sym : ∀ s, x (nS s) = - x s
  f : S → ℝ
  f_nonneg : ∀ s, 0 ≤ f s
  f_sum : ∑ s, f s = 1
  f_sym : ∀ s, f (nS s) = f s
  /-- staying out is possible -/
  zero : S
  x_zero : x zero = 0

variable {T S : Type*} [Fintype T] [Fintype S] [DecidableEq S] (D : Data T S)

/-- A mixed strategy, symmetric as in Assumption X(i). -/
structure Strat where
  σ : T → S → ℝ
  nonneg : ∀ t s, 0 ≤ σ t s
  sum_one : ∀ t, ∑ s, σ t s = 1
  sym : ∀ t s, σ (D.nT t) (D.nS s) = σ t s

variable {D}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-- mass of insider orders of size `s` -/
def Strat.h (X : Strat D) (s : S) : ℝ := ∑ t, D.p t * X.σ t s
/-- value mass of insider orders of size `s` -/
def Strat.q (X : Strat D) (s : S) : ℝ := ∑ t, D.p t * D.v t * X.σ t s

/-- `X` is optimal against the insider's expected price `P`. -/
def Best (X : Strat D) (P : S → ℝ) : Prop :=
  ∀ t s s', 0 < D.p t → 0 < X.σ t s → D.x s' * (D.v t - P s') ≤ D.x s * (D.v t - P s)

/-- Dealer market: Bayes' rule for one order (it says nothing where the order has probability 0). -/
def DealerPrice (X : Strat D) (m : ℕ) (P : S → ℝ) : Prop :=
  ∀ s, (X.h s + m * D.f s) * P s = X.q s

/-- Transparent auction: the price depends on the orders without names, and obeys Bayes' rule. -/
structure AuctionPrice (X : Strat D) (m : ℕ) (P : (Fin (m+1) → S) → ℝ) : Prop where
  anon : ∀ (e : Equiv.Perm (Fin (m+1))) z, P (z ∘ e) = P z
  bayes : ∀ z, (∑ i, X.h (z i) * ∏ j ∈ univ.erase i, D.f (z j)) * P z
      = ∑ i, X.q (z i) * ∏ j ∈ univ.erase i, D.f (z j)

/-- the insider's expected price for order `s` in the auction -/
def expP (D : Data T S) (m : ℕ) (P : (Fin (m+1) → S) → ℝ) (s : S) : ℝ :=
  ∑ y : Fin m → S, (∏ j, D.f (y j)) * P (Fin.cons s y)

/-- average expected cost of a noise trader, dealer market -/
def costD (D : Data T S) (P : S → ℝ) : ℝ := ∑ s, D.f s * (D.x s * P s)

/-- average (over the `m` noise traders) expected cost, transparent auction -/
noncomputable def costA (X : Strat D) (m : ℕ) (P : (Fin (m+1) → S) → ℝ) : ℝ :=
  (∑ s, X.h s * ∑ y : Fin m → S, (∏ j, D.f (y j)) * ((∑ j, D.x (y j)) * P (Fin.cons s y))) / m

/-- profit of the insider made at size `s` when his expected price is `P` -/
def pi (X : Strat D) (P : S → ℝ) (s : S) : ℝ := D.x s * X.q s - D.x s * P s * X.h s

/-! ### Basic facts -/

lemma h_nonneg (X : Strat D) (s : S) : 0 ≤ X.h s :=
  sum_nonneg fun t _ => mul_nonneg (D.p_nonneg t) (X.nonneg t s)

lemma h_sum (X : Strat D) : ∑ s, X.h s = 1 := by
  unfold Strat.h; rw [sum_comm]; simp_rw [← mul_sum, X.sum_one, mul_one]; exact D.p_sum

def eT (D : Data T S) : T ≃ T := ⟨D.nT, D.nT, D.nT_inv, D.nT_inv⟩
def eS (D : Data T S) : S ≃ S := ⟨D.nS, D.nS, D.nS_inv, D.nS_inv⟩

lemma h_sym (X : Strat D) (s : S) : X.h (D.nS s) = X.h s := by
  unfold Strat.h; rw [← Equiv.sum_comp (eT D)]
  exact sum_congr rfl fun t _ => by simp only [eT, Equiv.coe_fn_mk, D.p_sym, X.sym]

lemma q_sym (X : Strat D) (s : S) : X.q (D.nS s) = - X.q s := by
  unfold Strat.q; rw [← Equiv.sum_comp (eT D), ← sum_neg_distrib]
  exact sum_congr rfl fun t _ => by simp only [eT, Equiv.coe_fn_mk, D.p_sym, D.v_sym, X.sym]; ring

lemma q_sum (X : Strat D) : ∑ s, X.q s = 0 := by
  have h1 : ∑ s, X.q s = - ∑ s, X.q s := by
    conv_lhs => rw [← Equiv.sum_comp (eS D)]
    rw [← sum_neg_distrib]; exact sum_congr rfl fun s _ => q_sym X s
  linarith

/-- an unused size carries no value -/
lemma q_zero_of_h (X : Strat D) (s : S) (h0 : X.h s = 0) : X.q s = 0 := by
  have := (sum_eq_zero_iff_of_nonneg
    (fun t _ => mul_nonneg (D.p_nonneg t) (X.nonneg t s))).1 h0
  exact sum_eq_zero fun t ht => by
    have := this t ht
    calc D.p t * D.v t * X.σ t s = D.v t * (D.p t * X.σ t s) := by ring
      _ = 0 := by rw [this, mul_zero]

/-- Signs: an order and the value behind it have the same sign. -/
lemma sign (X : Strat D) (P : S → ℝ) (hB : Best X P) (t : T) (s : S)
    (hp : 0 < D.p t) (hs : 0 < X.σ t s) : 0 ≤ D.x s * D.v t := by
  have h1 := hB t s (D.nS s) hp hs
  have h2 := hB (D.nT t) (D.nS s) s (by rw [D.p_sym]; exact hp) (by rw [X.sym]; exact hs)
  rw [D.v_sym, D.x_sym] at h2; rw [D.x_sym] at h1
  nlinarith

lemma xq_nonneg (X : Strat D) (P : S → ℝ) (hB : Best X P) (s : S) : 0 ≤ D.x s * X.q s := by
  unfold Strat.q; rw [mul_sum]
  refine sum_nonneg fun t _ => ?_
  rcases (D.p_nonneg t).eq_or_lt with h | h
  · rw [← h]; simp
  rcases (X.nonneg t s).eq_or_lt with h' | h'
  · rw [← h']; simp
  have := sign X P hB t s h h'
  calc 0 ≤ D.p t * X.σ t s * (D.x s * D.v t) := by positivity
    _ = _ := by ring

/-! ### Step 1 -/
lemma step1 (X : Strat D) (m : ℕ) (P : S → ℝ) (hP : DealerPrice X m P) (s : S) :
    pi X P s = m * D.f s * (D.x s * P s) := by
  unfold pi; rw [← hP s]; ring

/-! ### Step 2 -/
lemma sum_prod (m : ℕ) (f : S → ℝ) (hf : ∑ s, f s = 1) : ∑ y : Fin m → S, ∏ j, f (y j) = 1 := by
  have := (Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset S)) (fun _ s => f s)).symm
  simpa [hf] using this

lemma sum_marg (m : ℕ) (f g : S → ℝ) (hf : ∑ s, f s = 1) (i : Fin m) :
    ∑ y : Fin m → S, (∏ j, f (y j)) * g (y i) = ∑ s, f s * g s := by
  have key := (Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset S))
    (fun j s => if j = i then f s * g s else f s)).symm
  have l : ∀ y : Fin m → S, (∏ j, if j = i then f (y j) * g (y j) else f (y j))
      = (∏ j, f (y j)) * g (y i) := by
    intro y
    have : ∀ j, (if j = i then f (y j) * g (y j) else f (y j))
        = f (y j) * (if j = i then g (y j) else 1) := by intro j; split_ifs <;> simp
    simp_rw [this, prod_mul_distrib]; simp
  have r : (∏ j : Fin m, ∑ s, if j = i then f s * g s else f s) = ∑ s, f s * g s := by
    rw [prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj, hf]
    · simp
  simp only [Fintype.piFinset_univ] at key
  simp_rw [l] at key; rw [key, r]

/-- the likelihood ratios of the noise orders -/
noncomputable def R (X : Strat D) {m : ℕ} (y : Fin m → S) : ℝ := ∑ j, X.h (y j) / D.f (y j)
noncomputable def Qy (X : Strat D) {m : ℕ} (y : Fin m → S) : ℝ := ∑ j, X.q (y j) / D.f (y j)

lemma R_nonneg (X : Strat D) {m : ℕ} (y : Fin m → S) : 0 ≤ R X y :=
  sum_nonneg fun j _ => div_nonneg (h_nonneg X _) (D.f_nonneg _)

lemma bayes_cons (X : Strat D) (m : ℕ) (P) (hP : AuctionPrice X m P) (s : S) (y : Fin m → S)
    (hy : 0 < ∏ j, D.f (y j)) :
    (X.h s + D.f s * R X y) * P (Fin.cons s y) = X.q s + D.f s * Qy X y := by
  have hne : ∀ j, D.f (y j) ≠ 0 := fun j h => hy.ne' (prod_eq_zero (mem_univ j) h)
  have gen : ∀ g : S → ℝ, (∑ i : Fin (m+1), g ((Fin.cons s y : Fin (m+1) → S) i)
        * ∏ j ∈ univ.erase i, D.f ((Fin.cons s y : Fin (m+1) → S) j))
      = (∏ j, D.f (y j)) * (g s + D.f s * ∑ j, g (y j) / D.f (y j)) := by
    intro g
    have full : (∏ j : Fin (m+1), D.f ((Fin.cons s y : Fin (m+1) → S) j))
        = D.f s * ∏ j, D.f (y j) := by rw [Fin.prod_univ_succ]; simp
    rw [Fin.sum_univ_succ]
    have h0 : ∏ j ∈ univ.erase (0 : Fin (m+1)), D.f ((Fin.cons s y : Fin (m+1) → S) j)
        = ∏ j, D.f (y j) := by
      have : univ.erase (0 : Fin (m+1)) = univ.map (Fin.succEmb m) := by
        ext j; simp only [mem_erase, mem_univ, and_true, mem_map, true_and]
        constructor
        · intro h; exact ⟨j.pred h, by simp⟩
        · rintro ⟨a, rfl⟩; exact Fin.succ_ne_zero a
      rw [this, prod_map]; simp
    have hs : ∀ j : Fin m, ∏ k ∈ univ.erase j.succ, D.f ((Fin.cons s y : Fin (m+1) → S) k)
        = D.f s * (∏ k, D.f (y k)) / D.f (y j) := by
      intro j; rw [eq_div_iff (hne j), ← full]
      have := prod_erase_mul univ (fun k => D.f ((Fin.cons s y : Fin (m+1) → S) k)) (mem_univ j.succ)
      simpa using this
    rw [h0]; simp only [Fin.cons_zero, Fin.cons_succ, hs]
    rw [mul_add, mul_sum, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun j _ => by ring
  have b := hP.bayes (Fin.cons s y)
  rw [gen X.h, gen X.q] at b
  have : (∏ j, D.f (y j)) * ((X.h s + D.f s * R X y) * P (Fin.cons s y))
      = (∏ j, D.f (y j)) * (X.q s + D.f s * Qy X y) := by
    unfold R Qy; linarith
  exact mul_left_cancel₀ hy.ne' this

def eY (D : Data T S) (m : ℕ) : (Fin m → S) ≃ (Fin m → S) :=
  ⟨fun y j => D.nS (y j), fun y j => D.nS (y j), fun y => by simp [D.nS_inv], fun y => by simp [D.nS_inv]⟩

/-- Sign flip: the expected price is `q s * E[1/(h s + f s * R)]`. -/
lemma expP_eq (X : Strat D) (m : ℕ) (P) (hP : AuctionPrice X m P) (s : S) (hs : 0 < X.h s) :
    expP D m P s = X.q s * ∑ y : Fin m → S, (∏ j, D.f (y j)) * (1 / (X.h s + D.f s * R X y)) := by
  have pos : ∀ y : Fin m → S, 0 < X.h s + D.f s * R X y := fun y =>
    add_pos_of_pos_of_nonneg hs (mul_nonneg (D.f_nonneg s) (R_nonneg X y))
  have e1 : expP D m P s = ∑ y : Fin m → S, ((∏ j, D.f (y j)) * (1 / (X.h s + D.f s * R X y)) * X.q s
      + D.f s * ((∏ j, D.f (y j)) * (Qy X y / (X.h s + D.f s * R X y)))) := by
    refine sum_congr rfl fun y _ => ?_
    rcases (prod_nonneg fun j (_ : j ∈ univ) => D.f_nonneg (y j)).eq_or_lt with h | h
    · rw [← h]; simp
    · have b := bayes_cons X m P hP s y h
      have : P (Fin.cons s y) = (X.q s + D.f s * Qy X y) / (X.h s + D.f s * R X y) := by
        rw [eq_div_iff (pos y).ne']; linarith
      rw [this]; ring
  have odd : ∑ y : Fin m → S, (∏ j, D.f (y j)) * (Qy X y / (X.h s + D.f s * R X y)) = 0 := by
    have : ∑ y : Fin m → S, (∏ j, D.f (y j)) * (Qy X y / (X.h s + D.f s * R X y))
        = - ∑ y : Fin m → S, (∏ j, D.f (y j)) * (Qy X y / (X.h s + D.f s * R X y)) := by
      conv_lhs => rw [← Equiv.sum_comp (eY D m)]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      have hR : R X (eY D m y) = R X y := by simp [R, eY, h_sym, D.f_sym]
      have hQ : Qy X (eY D m y) = - Qy X y := by simp [Qy, eY, q_sym, D.f_sym, neg_div]
      rw [hR, hQ]; simp only [eY, Equiv.coe_fn_mk, D.f_sym]; ring
    linarith
  rw [e1, sum_add_distrib, ← mul_sum, odd, ← sum_mul]; ring

lemma ER_le (X : Strat D) (m : ℕ) : ∑ y : Fin m → S, (∏ j, D.f (y j)) * R X y ≤ m := by
  unfold R; simp_rw [mul_sum]; rw [sum_comm]
  simp_rw [sum_marg m D.f (fun s => X.h s / D.f s) D.f_sum]
  have : ∑ s, D.f s * (X.h s / D.f s) ≤ 1 := by
    rw [← h_sum X]; refine sum_le_sum fun s _ => ?_
    rcases (D.f_nonneg s).eq_or_lt with h | h
    · rw [← h]; simpa using h_nonneg X s
    · rw [mul_div_cancel₀ _ h.ne']
  calc _ = (m : ℝ) * ∑ s, D.f s * (X.h s / D.f s) := by simp
    _ ≤ m * 1 := by gcongr
    _ = m := mul_one _

lemma step2 (X : Strat D) (m : ℕ) (P) (hP : AuctionPrice X m P) (hB : Best X (expP D m P)) (s : S)
    (hs : 0 < X.h s) : pi X (expP D m P) s ≤ m * D.f s * (D.x s * expP D m P s) := by
  set D0 := X.h s + m * D.f s with hD0
  have fn := D.f_nonneg s
  have D0pos : 0 < D0 := by positivity
  set E := ∑ y : Fin m → S, (∏ j, D.f (y j)) * (1 / (X.h s + D.f s * R X y)) with hE
  have jensen : 1 / D0 ≤ E := by
    have tang : ∀ y : Fin m → S, (∏ j, D.f (y j)) * (2 / D0 - (X.h s + D.f s * R X y) / D0^2)
        ≤ (∏ j, D.f (y j)) * (1 / (X.h s + D.f s * R X y)) := by
      intro y
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => D.f_nonneg _)
      have pos : 0 < X.h s + D.f s * R X y :=
        add_pos_of_pos_of_nonneg hs (mul_nonneg fn (R_nonneg X y))
      set d := X.h s + D.f s * R X y
      have : 1 / d - (2 / D0 - d / D0^2) = (D0 - d)^2 / (d * D0^2) := by field_simp; ring
      have : 0 ≤ (D0 - d)^2 / (d * D0^2) := by positivity
      linarith
    have s1 := sum_le_sum fun y (_ : y ∈ (univ : Finset (Fin m → S))) => tang y
    have s2 : ∑ y : Fin m → S, (∏ j, D.f (y j)) * (2 / D0 - (X.h s + D.f s * R X y) / D0^2)
        = (2 / D0 - X.h s / D0^2) * (∑ y : Fin m → S, ∏ j, D.f (y j))
          - D.f s / D0^2 * ∑ y : Fin m → S, (∏ j, D.f (y j)) * R X y := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [s2, sum_prod m D.f D.f_sum] at s1
    have s3 : D.f s / D0^2 * ∑ y : Fin m → S, (∏ j, D.f (y j)) * R X y ≤ D.f s / D0^2 * m :=
      mul_le_mul_of_nonneg_left (ER_le X m) (by positivity)
    have s4 : 2 / D0 - X.h s / D0^2 - D.f s / D0^2 * m = 1 / D0 := by
      field_simp; rw [hD0]; ring
    linarith
  have e := expP_eq X m P hP s hs
  have xq := xq_nonneg X _ hB s
  have : D.x s * X.q s ≤ D0 * (D.x s * expP D m P s) := by
    rw [e]
    have : 1 ≤ D0 * E := by
      have := mul_le_mul_of_nonneg_left jensen D0pos.le
      rwa [mul_one_div_cancel D0pos.ne'] at this
    nlinarith
  unfold pi; rw [hD0] at this; nlinarith

/-! ### Step 3 -/

/-- total profit of the insider -/
def Pi (X : Strat D) (P : S → ℝ) : ℝ := ∑ s, pi X P s

theorem profit_le (XA XD : Strat D) (m : ℕ) (PA : (Fin (m+1) → S) → ℝ) (PD : S → ℝ)
    (hA : AuctionPrice XA m PA) (hD : DealerPrice XD m PD)
    (bA : Best XA (expP D m PA)) (bD : Best XD PD) :
    Pi XA (expP D m PA) ≤ Pi XD PD := by
  classical
  set A := expP D m PA with hAdef
  let J : S → Prop := fun s => D.x s * A s < D.x s * PD s
  have piT : ∀ (X : Strat D) (P : S → ℝ) (s : S),
      pi X P s = ∑ t, D.p t * X.σ t s * (D.x s * (D.v t - P s)) := by
    intro X P s; unfold pi Strat.q Strat.h; rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  -- (a)
  have a1 : ∀ s, J s → pi XA A s ≤ pi XD PD s := by
    intro s hs
    rw [step1 XD m PD hD s]
    have fn := D.f_nonneg s
    rcases (h_nonneg XA s).eq_or_lt with h | h
    · have : pi XA A s = 0 := by unfold pi; rw [q_zero_of_h XA s h.symm, ← h]; ring
      rw [this]
      rcases fn.eq_or_lt with f0 | f0
      · rw [← f0]; simp
      have hh := h_nonneg XD s
      have xq := xq_nonneg XD PD bD s
      rcases Nat.eq_zero_or_pos m with m0 | m0
      · subst m0; simp
      have mp : (0:ℝ) < m := by exact_mod_cast m0
      have den : 0 < XD.h s + m * D.f s := by positivity
      have : 0 ≤ (XD.h s + m * D.f s) * (D.x s * PD s) := by
        have := hD s
        calc 0 ≤ D.x s * XD.q s := xq
          _ = _ := by rw [← this]; ring
      have := nonneg_of_mul_nonneg_right this den
      positivity
    · have := step2 XA m PA hA bA s h
      have := mul_le_mul_of_nonneg_left hs.le (show (0:ℝ) ≤ m * D.f s by positivity)
      linarith
  -- types: weight kept in each market outside J
  have key : ∀ t, ∑ s, (if J s then 0 else D.p t * XA.σ t s * (D.x s * (D.v t - A s)))
      ≤ ∑ s, (if J s then 0 else D.p t * XD.σ t s * (D.x s * (D.v t - PD s))) := by
    intro t
    rcases (D.p_nonneg t).eq_or_lt with p0 | p0
    · rw [← p0]; simp
    obtain ⟨d, -, hd⟩ : ∃ d ∈ (univ : Finset S), 0 < XD.σ t d := by
      by_contra hc; push Not at hc
      have := sum_nonpos hc; rw [XD.sum_one] at this; linarith
    set U := D.x d * (D.v t - PD d) with hU
    have Umax : ∀ s, D.x s * (D.v t - PD s) ≤ U := fun s => bD t d s p0 hd
    have Ueq : ∀ s, 0 < XD.σ t s → D.x s * (D.v t - PD s) = U := fun s hs =>
      le_antisymm (Umax s) (bD t s d p0 hs)
    have U0 : 0 ≤ U := by have := Umax D.zero; rwa [D.x_zero, zero_mul] at this
    by_cases hj : ∃ j, J j ∧ 0 < XD.σ t j
    · -- (c): then only J is used in the auction
      obtain ⟨j, Jj, sj⟩ := hj
      have lhs : ∑ s, (if J s then 0 else D.p t * XA.σ t s * (D.x s * (D.v t - A s))) = 0 := by
        refine sum_eq_zero fun s _ => ?_
        split_ifs with hs
        · rfl
        rcases (XA.nonneg t s).eq_or_lt with h | h
        · rw [← h]; simp
        exfalso
        have h1 := bA t s j p0 h
        have h2 := Umax s
        have h3 := Ueq j sj
        have h4 : D.x s * PD s ≤ D.x s * A s := not_lt.1 hs
        have h5 : D.x j * A j < D.x j * PD j := Jj
        linarith [mul_sub (D.x s) (D.v t) (A s), mul_sub (D.x s) (D.v t) (PD s),
          mul_sub (D.x j) (D.v t) (A j), mul_sub (D.x j) (D.v t) (PD j)]
      rw [lhs]
      refine sum_nonneg fun s _ => ?_
      split_ifs
      · exact le_rfl
      rcases (XD.nonneg t s).eq_or_lt with h | h
      · rw [← h]; simp
      rw [Ueq s h]; positivity
    · push Not at hj
      have rhs : ∑ s, (if J s then 0 else D.p t * XD.σ t s * (D.x s * (D.v t - PD s))) = D.p t * U := by
        have : ∀ s, (if J s then 0 else D.p t * XD.σ t s * (D.x s * (D.v t - PD s)))
            = D.p t * U * XD.σ t s := by
          intro s
          rcases (XD.nonneg t s).eq_or_lt with h | h
          · rw [← h]; simp
          · have : ¬ J s := fun hs => absurd h (not_lt.2 (hj s hs))
            rw [if_neg this, Ueq s h]; ring
        simp_rw [this, ← mul_sum, XD.sum_one, mul_one]
      rw [rhs]
      calc _ ≤ ∑ s, D.p t * U * XA.σ t s := by
            refine sum_le_sum fun s _ => ?_
            have n := XA.nonneg t s
            split_ifs with hs
            · positivity
            have h4 : D.x s * PD s ≤ D.x s * A s := not_lt.1 hs
            have h2 := Umax s
            have : D.x s * (D.v t - A s) ≤ U := by
              linarith [mul_sub (D.x s) (D.v t) (A s), mul_sub (D.x s) (D.v t) (PD s)]
            have := mul_le_mul_of_nonneg_left this (mul_nonneg p0.le n)
            linarith
        _ = D.p t * U := by rw [← mul_sum, XA.sum_one, mul_one]
  have split : ∀ (X : Strat D) (P : S → ℝ), Pi X P = (∑ s, if J s then pi X P s else 0)
      + ∑ t, ∑ s, (if J s then 0 else D.p t * X.σ t s * (D.x s * (D.v t - P s))) := by
    intro X P; rw [sum_comm, ← sum_add_distrib]; unfold Pi
    refine sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · simp
    · rw [piT]; simp
  rw [split XA A, split XD PD]
  refine add_le_add (sum_le_sum fun s _ => ?_) (sum_le_sum fun t _ => key t)
  split_ifs with hs
  · exact a1 s hs
  · exact le_rfl

/-! ### Step 0: cost of the noise traders = profit of the insider -/

lemma costD_eq (X : Strat D) (m : ℕ) (P : S → ℝ) (hP : DealerPrice X m P) :
    m * costD D P = Pi X P := by
  unfold costD Pi; rw [mul_sum]
  exact sum_congr rfl fun s _ => by rw [step1 X m P hP s]; ring

lemma costA_eq (X : Strat D) (m : ℕ) (hm : 0 < m) (P) (hP : AuctionPrice X m P) :
    m * costA X m P = Pi X (expP D m P) := by
  have mne : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  -- total payment, insider at place 0
  let W : (Fin (m+1) → S) → ℝ := fun z => (∑ i, D.x (z i)) * P z
  have Wperm : ∀ (e : Equiv.Perm (Fin (m+1))) z, W (z ∘ e) = W z := by
    intro e z; simp only [W, hP.anon]; congr 1
    exact Equiv.sum_comp e fun i => D.x (z i)
  have move : ∀ (g : S → ℝ) (F : (Fin (m+1) → S) → ℝ), (∀ (e : Equiv.Perm (Fin (m+1))) z, F (z ∘ e) = F z) →
      ∀ i, ∑ z, (g (z i) * ∏ j ∈ univ.erase i, D.f (z j)) * F z
        = ∑ z, (g (z 0) * ∏ j ∈ univ.erase 0, D.f (z j)) * F z := by
    intro g F hF i
    let e : Equiv.Perm (Fin (m+1)) := Equiv.swap 0 i
    rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl S))]
    refine sum_congr rfl fun z _ => ?_
    have hz : (Equiv.arrowCongr e (Equiv.refl S)) z = z ∘ e := by
      funext k; simp [Equiv.arrowCongr, e]
    rw [hz, hF e z]
    have h1 : (z ∘ e) i = z 0 := by simp [e]
    have h2 : ∏ j ∈ univ.erase i, D.f ((z ∘ e) j) = ∏ j ∈ univ.erase 0, D.f (z j) := by
      refine prod_bij (fun j _ => e j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_erase, mem_univ, and_true] at hj ⊢
        intro h; apply hj; have := congrArg e h; simpa [e] using this
      · intro a _ b _ h; exact e.injective h
      · intro b hb; refine ⟨e b, ?_, by simp [e]⟩
        simp only [mem_erase, mem_univ, and_true] at hb ⊢
        intro h; apply hb; have := congrArg e h; simpa [e] using this
      · intro j _; rfl
    rw [h1, h2]
  have avg : ∑ z : Fin (m+1) → S, (X.h (z 0) * ∏ j ∈ univ.erase 0, D.f (z j)) * W z
      = ∑ z : Fin (m+1) → S, (X.q (z 0) * ∏ j ∈ univ.erase 0, D.f (z j)) * (∑ i, D.x (z i)) := by
    have l : ((m:ℝ)+1) * ∑ z : Fin (m+1) → S, (X.h (z 0) * ∏ j ∈ univ.erase 0, D.f (z j)) * W z
        = ∑ z : Fin (m+1) → S, (∑ i, X.h (z i) * ∏ j ∈ univ.erase i, D.f (z j)) * W z := by
      simp_rw [sum_mul]; rw [sum_comm]; simp_rw [move X.h W Wperm]; simp
    have r : ((m:ℝ)+1) * ∑ z : Fin (m+1) → S, (X.q (z 0) * ∏ j ∈ univ.erase 0, D.f (z j)) * (∑ i, D.x (z i))
        = ∑ z : Fin (m+1) → S, (∑ i, X.q (z i) * ∏ j ∈ univ.erase i, D.f (z j)) * (∑ i, D.x (z i)) := by
      simp_rw [sum_mul _ _ (∑ i, D.x _)]; rw [sum_comm]
      simp_rw [move X.q (fun z : Fin (m+1) → S => ∑ i, D.x (z i))
        (fun e z => Equiv.sum_comp e (fun i => D.x (z i)))]; simp
    have : ((m:ℝ)+1) ≠ 0 := by positivity
    refine mul_left_cancel₀ this ?_
    rw [l, r]; refine sum_congr rfl fun z _ => ?_
    rw [← hP.bayes z]; simp only [W]; ring
  -- split place 0 from the rest
  have cons : ∀ F : (Fin (m+1) → S) → ℝ, ∑ z, F z = ∑ s, ∑ y : Fin m → S, F (Fin.cons s y) := by
    intro F
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => S)).sum_comp, Fintype.sum_prod_type]; rfl
  have er : ∀ (s : S) (y : Fin m → S),
      ∏ j ∈ univ.erase (0 : Fin (m+1)), D.f ((Fin.cons s y : Fin (m+1) → S) j) = ∏ j, D.f (y j) := by
    intro s y
    have : univ.erase (0 : Fin (m+1)) = univ.map (Fin.succEmb m) := by
      ext j; simp only [mem_erase, mem_univ, and_true, mem_map, true_and]
      constructor
      · intro h; exact ⟨j.pred h, by simp⟩
      · rintro ⟨a, rfl⟩; exact Fin.succ_ne_zero a
    rw [this, prod_map]; simp
  rw [cons, cons] at avg
  simp only [W, er, Fin.cons_zero, Fin.sum_univ_succ, Fin.cons_succ] at avg
  -- right side: only the insider's own order counts
  have fx : ∑ s, D.f s * D.x s = 0 := by
    have : ∑ s, D.f s * D.x s = - ∑ s, D.f s * D.x s := by
      conv_lhs => rw [← Equiv.sum_comp (eS D)]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun s _ => by simp only [eS, Equiv.coe_fn_mk, D.f_sym, D.x_sym]; ring
    linarith
  have R1 : ∑ s, ∑ y : Fin m → S, X.q s * (∏ j, D.f (y j)) * (D.x s + ∑ j, D.x (y j))
      = ∑ s, X.q s * D.x s := by
    refine sum_congr rfl fun s _ => ?_
    have : ∀ y : Fin m → S, X.q s * (∏ j, D.f (y j)) * (D.x s + ∑ j, D.x (y j))
        = X.q s * D.x s * (∏ j, D.f (y j)) + X.q s * ∑ j, (∏ k, D.f (y k)) * D.x (y j) := by
      intro y; rw [← mul_sum]; ring
    have z0 : ∑ y : Fin m → S, ∑ j, (∏ k, D.f (y k)) * D.x (y j) = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun j _ => by rw [sum_marg m D.f D.x D.f_sum j, fx]
    rw [sum_congr rfl fun y _ => this y, sum_add_distrib, ← mul_sum, ← mul_sum, z0,
      sum_prod m D.f D.f_sum]; ring
  have L1 : ∑ s, ∑ y : Fin m → S, X.h s * (∏ j, D.f (y j)) * ((D.x s + ∑ j, D.x (y j)) * P (Fin.cons s y))
      = ∑ s, X.h s * (D.x s * expP D m P s) + m * costA X m P := by
    unfold costA; rw [mul_div_cancel₀ _ mne, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold expP; rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [R1, L1] at avg
  unfold Pi pi; rw [sum_sub_distrib]
  have : ∑ s, D.x s * X.q s = ∑ s, X.q s * D.x s := sum_congr rfl fun s _ => mul_comm _ _
  have : ∑ s, D.x s * expP D m P s * X.h s = ∑ s, X.h s * (D.x s * expP D m P s) :=
    sum_congr rfl fun s _ => by ring
  linarith

/-- **Main theorem.** For every symmetric equilibrium of the transparent auction and every symmetric
equilibrium of the dealer market, the average expected cost of a noise trader is not higher in the auction. -/
theorem main (XA XD : Strat D) (m : ℕ) (hm : 0 < m) (PA : (Fin (m+1) → S) → ℝ) (PD : S → ℝ)
    (hA : AuctionPrice XA m PA) (hD : DealerPrice XD m PD)
    (bA : Best XA (expP D m PA)) (bD : Best XD PD) :
    costA XA m PA ≤ costD D PD := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have h := profit_le XA XD m PA PD hA hD bA bD
  rw [← costA_eq XA m hm PA hA, ← costD_eq XD m PD hD] at h
  exact le_of_mul_le_mul_left h mp

/-! ### The hypotheses can be met: value ±1, one noise trader who buys or sells one unit -/
namespace Example

noncomputable def E0 : Data (Fin 2) (Fin 3) where
  v := ![-1, 1]
  p := ![1/2, 1/2]
  nT := ![1, 0]
  nT_inv := by intro t; fin_cases t <;> rfl
  p_nonneg := by intro t; fin_cases t <;> simp
  p_sum := by simp [Fin.sum_univ_succ]; norm_num
  p_sym := by intro t; fin_cases t <;> simp
  v_sym := by intro t; fin_cases t <;> simp
  x := ![-1, 0, 1]
  nS := ![2, 1, 0]
  nS_inv := by intro s; fin_cases s <;> rfl
  x_sym := by intro s; fin_cases s <;> simp
  f := ![1/2, 0, 1/2]
  f_nonneg := by intro s; fin_cases s <;> simp
  f_sum := by simp [Fin.sum_univ_succ]; norm_num
  f_sym := by intro s; fin_cases s <;> simp
  zero := 1
  x_zero := by simp

noncomputable def X0 : Strat E0 where
  σ := ![![1, 0, 0], ![0, 0, 1]]
  nonneg := by intro t s; fin_cases t <;> fin_cases s <;> simp
  sum_one := by intro t; fin_cases t <;> simp [Fin.sum_univ_succ]
  sym := by intro t s; fin_cases t <;> fin_cases s <;> simp [E0]

noncomputable def PD : Fin 3 → ℝ := ![-1/2, 0, 1/2]
noncomputable def PA (z : Fin (1+1) → Fin 3) : ℝ := (∑ i, E0.x (z i)) / 2

lemma hh : X0.h = ![1/2, 0, 1/2] := by
  funext s; fin_cases s <;> simp [Strat.h, X0, E0, Fin.sum_univ_succ]
lemma hq : X0.q = ![-1/2, 0, 1/2] := by
  funext s; fin_cases s <;> simp [Strat.q, X0, E0, Fin.sum_univ_succ] <;> norm_num

lemma dealer : DealerPrice X0 1 PD := by
  intro s; rw [hh, hq]; fin_cases s <;> simp [E0, PD] <;> norm_num

lemma auction : AuctionPrice X0 1 PA where
  anon e z := by
    unfold PA; congr 1; exact Equiv.sum_comp e fun i => E0.x (z i)
  bayes z := by
    have e0 : (univ : Finset (Fin (1+1))).erase 0 = {1} := by decide
    have e1 : (univ : Finset (Fin (1+1))).erase 1 = {0} := by decide
    have two : ∀ g : Fin (1+1) → ℝ, ∑ i, g i = g 0 + g 1 := fun g => Fin.sum_univ_two g
    unfold PA
    rw [two, two, two, e0, e1, prod_singleton, prod_singleton, hh, hq]
    generalize z 0 = a; generalize z 1 = b
    fin_cases a <;> fin_cases b <;> simp [E0] <;> norm_num

lemma ePA : expP E0 1 PA = ![-1/2, 0, 1/2] := by
  funext s
  unfold expP
  rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  fin_cases s <;> simp [PA, E0, Fin.sum_univ_succ] <;> norm_num

lemma best : Best X0 (![-1/2, 0, 1/2] : Fin 3 → ℝ) := by
  intro t s s' _ hs
  fin_cases t <;> fin_cases s <;> simp [X0] at hs <;> fin_cases s' <;> simp [E0] <;> norm_num

/-- both markets have an equilibrium here, so the theorem is not empty -/
theorem nonempty : DealerPrice X0 1 PD ∧ AuctionPrice X0 1 PA ∧ Best X0 PD ∧ Best X0 (expP E0 1 PA) :=
  ⟨dealer, auction, best, by rw [ePA]; exact best⟩

end Example

end PR

#print axioms PR.main
#print axioms PR.Example.nonempty
