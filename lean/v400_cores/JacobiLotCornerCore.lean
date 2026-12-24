/-
JacobiLotCornerCore: the round-trip form on a transition path (Section 7.14.2 of Edition v39.0).

* Part 1: the Jacobi (tridiagonal) pivot criterion.
* Part 2: `igr:thm:chain`: the round-trip form is tridiagonal; exact test on finitely
  supported round trips, and strict negativity under the certificate `igr:eq:super`.
* Part 3: `igr:lem:L`: the shape of the threshold `𝓛_c`.
* Part 4: `igr:lem:id` and `igr:thm:gap` for solutions of `jbs:eq:path`.
* Part 5: `igr:thm:lot`: the lot corner `ι = 0`.

Indexing: batch `t ≥ 1` of the text is index `n = t - 1`. The sequence `g` keeps the index of
the text, so `g 0` is the prior gap and `g (n+1)` is the post-trade gap of batch `n`.
The module imports only Mathlib.
-/
import Mathlib

open Real Set Filter Topology

namespace FamaV400.JacobiLot

/-! ## Part 1: Jacobi forms -/

/-- The Jacobi form on the coordinates `0, …, n` with diagonal `d` and off-diagonal `-o`. -/
def J (d o m : ℕ → ℝ) : ℕ → ℝ
  | 0 => d 0 * m 0 ^ 2
  | n + 1 => J d o m n + d (n + 1) * m (n + 1) ^ 2 - 2 * o n * m n * m (n + 1)

/-- The pivots of the Jacobi form. -/
noncomputable def piv (d o : ℕ → ℝ) : ℕ → ℝ
  | 0 => d 0
  | n + 1 => d (n + 1) - o n ^ 2 / piv d o n

theorem J_congr (d o : ℕ → ℝ) {m m' : ℕ → ℝ} :
    ∀ n, (∀ t ≤ n, m t = m' t) → J d o m n = J d o m' n
  | 0, h => by simp [J, h 0 le_rfl]
  | n + 1, h => by
    have ih := J_congr d o (m := m) (m' := m') n fun t ht => h t (ht.trans n.le_succ)
    simp only [J, ih, h n n.le_succ, h (n + 1) le_rfl]

/-- Completion of the square. -/
theorem J_eq_sum_squares (d o m : ℕ → ℝ) :
    ∀ n, (∀ t < n, piv d o t ≠ 0) →
      J d o m n = (∑ t ∈ Finset.range n,
        piv d o t * (m t - o t / piv d o t * m (t + 1)) ^ 2) + piv d o n * m n ^ 2
  | 0, _ => by simp [J, piv]
  | n + 1, h => by
    have ih := J_eq_sum_squares d o m n fun t ht => h t (ht.trans n.lt_succ_self)
    have hn := h n n.lt_succ_self
    rw [J, ih, Finset.sum_range_succ, piv]
    field_simp
    ring

/-- Positive pivots: the form is positive definite. -/
theorem J_pos_of_piv_pos (d o m : ℕ → ℝ) (n : ℕ) (h : ∀ t ≤ n, 0 < piv d o t) :
    0 ≤ J d o m n ∧ (J d o m n = 0 → ∀ t ≤ n, m t = 0) := by
  have e := J_eq_sum_squares d o m n fun t ht => (h t ht.le).ne'
  have nn : ∀ t ∈ Finset.range n,
      0 ≤ piv d o t * (m t - o t / piv d o t * m (t + 1)) ^ 2 := fun t ht =>
    mul_nonneg (h t (Finset.mem_range.mp ht).le).le (sq_nonneg _)
  have last : 0 ≤ piv d o n * m n ^ 2 := mul_nonneg (h n le_rfl).le (sq_nonneg _)
  refine ⟨by rw [e]; exact add_nonneg (Finset.sum_nonneg nn) last, fun h0 => ?_⟩
  rw [e] at h0
  have s0 := Finset.sum_nonneg nn
  have hs : (∑ t ∈ Finset.range n,
      piv d o t * (m t - o t / piv d o t * m (t + 1)) ^ 2) = 0 := by linarith
  have hl : piv d o n * m n ^ 2 = 0 := by linarith
  have mn : m n = 0 := by
    rcases mul_eq_zero.mp hl with h1 | h1
    · exact absurd h1 (h n le_rfl).ne'
    · exact pow_eq_zero_iff two_ne_zero |>.mp h1
  have sq0 := (Finset.sum_eq_zero_iff_of_nonneg nn).mp hs
  have down : ∀ k ≤ n, m (n - k) = 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using mn
    | succ k ih =>
      intro hk
      have hlt : n - (k + 1) < n := by omega
      have h1 := sq0 (n - (k + 1)) (Finset.mem_range.mpr hlt)
      have h2 : n - (k + 1) + 1 = n - k := by omega
      rcases mul_eq_zero.mp h1 with h3 | h3
      · exact absurd h3 (h _ hlt.le).ne'
      · have h4 := pow_eq_zero_iff two_ne_zero |>.mp h3
        rw [h2, ih (by omega), mul_zero, sub_zero] at h4
        exact h4
  intro t ht
  have := down (n - t) (by omega)
  rwa [show n - (n - t) = t by omega] at this

/-- The first nonpositive pivot gives a vector on one more coordinate with a negative value. -/
theorem exists_J_neg (d o : ℕ → ℝ) (hd : ∀ t, 0 < d t) (ho : ∀ t, 0 < o t) (n : ℕ)
    (hpos : ∀ t < n, 0 < piv d o t) (hn : piv d o n ≤ 0) :
    ∃ m : ℕ → ℝ, J d o m (n + 1) < 0 := by
  set ε := o n / d (n + 1) with hε
  set m : ℕ → ℝ := fun t =>
    if t ≤ n then ∏ s ∈ Finset.Ico t n, o s / piv d o s else ε with hm
  have mn : m n = 1 := by simp [hm]
  have mn1 : m (n + 1) = ε := by simp [hm]
  have back : ∀ t < n, m t = o t / piv d o t * m (t + 1) := by
    intro t ht
    have h1 : t ≤ n := ht.le
    have h2 : t + 1 ≤ n := ht
    simp only [hm, ite_eq_left h1, ite_eq_left h2]
    exact Finset.prod_eq_prod_Ico_succ_bot ht fun s => o s / piv d o s
  have Jn : J d o m n = piv d o n := by
    rw [J_eq_sum_squares d o m n fun t ht => (hpos t ht).ne']
    rw [Finset.sum_eq_zero, mn]
    · ring
    · intro t ht
      have e := back t (Finset.mem_range.mp ht)
      rw [← e]; ring
  refine ⟨m, ?_⟩
  rw [J, Jn, mn, mn1]
  have e : d (n + 1) * ε ^ 2 = o n * ε := by
    have := (hd (n + 1)).ne'
    rw [hε]; field_simp
  have : 0 < o n * ε := mul_pos (ho n) (div_pos (ho n) (hd _))
  linarith

/-- `h_t = pivot / diagonal`. -/
noncomputable def hseq (d o : ℕ → ℝ) (n : ℕ) : ℝ := piv d o n / d n

/-- The chain-sequence recursion `h₁ = 1`, `h_{t+1} = 1 - κ_t / h_t`. -/
theorem hseq_zero (d o : ℕ → ℝ) (h : d 0 ≠ 0) : hseq d o 0 = 1 := by
  simp [hseq, piv, h]

theorem hseq_succ (d o : ℕ → ℝ) (n : ℕ) (hd : d n ≠ 0) (hd1 : d (n + 1) ≠ 0) :
    hseq d o (n + 1) = 1 - o n ^ 2 / (d n * d (n + 1)) / hseq d o n := by
  unfold hseq
  rw [piv]
  rcases eq_or_ne (piv d o n) 0 with h | h
  · simp [h, hd1]
  · field_simp

/-! ## Part 2: the round-trip form -/

/-- The noiseless gap `ω`, with `ω₁ = 0` and `ω_{t+1} = α (θ_t ω_t - λ_t x_t)`. -/
def omg (α : ℝ) (θ lam x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => α * (θ n * omg α θ lam x n - lam n * x n)

/-- The post-trade displacement `m_t = θ_t ω_t - λ_t x_t`. -/
def disp (α : ℝ) (θ lam x : ℕ → ℝ) (n : ℕ) : ℝ := θ n * omg α θ lam x n - lam n * x n

/-- The `t`-th term of the round-trip form. -/
def term (α q : ℝ) (θ lam x : ℕ → ℝ) (n : ℕ) : ℝ := q ^ n * (x n * disp α θ lam x n)

/-- The round-trip form `𝒬(x)`, the geometric average of `x_t (θ_t ω_t - λ_t x_t)`. -/
noncomputable def Qform (α q : ℝ) (θ lam x : ℕ → ℝ) : ℝ := (1 - q) * ∑' n, term α q θ lam x n

/-- Diagonal of the Jacobi form of `𝒬`. -/
noncomputable def diag (q : ℝ) (lam : ℕ → ℝ) (n : ℕ) : ℝ := q ^ n / lam n

/-- Off-diagonal of the Jacobi form of `𝒬`. -/
noncomputable def offd (α q : ℝ) (θ lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  q ^ (n + 1) * α * θ (n + 1) / (2 * lam (n + 1))

/-- `κ_t = c₁ θ_{t+1}² λ_t / (4 λ_{t+1})`. -/
theorem kappa_eq (α q : ℝ) (θ lam : ℕ → ℝ) (n : ℕ) (hq : q ≠ 0) (h0 : lam n ≠ 0)
    (h1 : lam (n + 1) ≠ 0) :
    offd α q θ lam n ^ 2 / (diag q lam n * diag q lam (n + 1)) =
      q * α ^ 2 * θ (n + 1) ^ 2 * lam n / (4 * lam (n + 1)) := by
  unfold offd diag
  have : q ^ n ≠ 0 := pow_ne_zero _ hq
  rw [pow_succ]
  field_simp
  ring

section Chain

variable {α q : ℝ} {θ lam : ℕ → ℝ}

/-- The finite sums of `𝒬` are minus the Jacobi form in the displacements. -/
theorem sum_term_eq (hlam : ∀ n, lam n ≠ 0) (x : ℕ → ℝ) :
    ∀ n, ∑ t ∈ Finset.range (n + 1), term α q θ lam x t =
      -J (diag q lam) (offd α q θ lam) (disp α θ lam x) n
  | 0 => by
    have := hlam 0
    simp [term, disp, omg, J, diag]
    field_simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_term_eq hlam x n, J]
    have h1 := hlam (n + 1)
    have e : x (n + 1) =
        (θ (n + 1) * (α * disp α θ lam x n) - disp α θ lam x (n + 1)) / lam (n + 1) := by
      have e2 : disp α θ lam x (n + 1) =
          θ (n + 1) * (α * disp α θ lam x n) - lam (n + 1) * x (n + 1) := by
        simp only [disp, omg]
      rw [e2]; field_simp; ring
    unfold term
    conv_lhs => rw [e]
    unfold diag offd
    field_simp
    ring_nf

/-- Orders that produce given displacements `m`. -/
noncomputable def ordersOf (α : ℝ) (θ lam m : ℕ → ℝ) : ℕ → ℝ
  | 0 => -m 0 / lam 0
  | n + 1 => (θ (n + 1) * (α * m n) - m (n + 1)) / lam (n + 1)

theorem disp_of_orders (hlam : ∀ n, lam n ≠ 0) (m x : ℕ → ℝ) (N : ℕ)
    (hx : ∀ t ≤ N, x t = ordersOf α θ lam m t) : ∀ t ≤ N, disp α θ lam x t = m t := by
  intro t
  induction t with
  | zero =>
    intro h
    have := hlam 0
    simp only [disp, omg, hx 0 h, ordersOf]
    field_simp
    ring
  | succ t ih =>
    intro h
    have e : omg α θ lam x (t + 1) = α * m t := by
      show α * disp α θ lam x t = α * m t
      rw [ih (by omega)]
    have := hlam (t + 1)
    unfold disp
    rw [e, hx _ h, ordersOf]
    field_simp
    ring

theorem Qform_of_support (hlam : ∀ n, lam n ≠ 0) (x : ℕ → ℝ) (N : ℕ) (hx : ∀ t, N < t → x t = 0) :
    Qform α q θ lam x =
      -((1 - q) * J (diag q lam) (offd α q θ lam) (disp α θ lam x) N) := by
  unfold Qform
  rw [tsum_eq_sum (s := Finset.range (N + 1)), sum_term_eq hlam]
  · ring
  · intro t ht
    have : N < t := by
      rw [Finset.mem_range] at ht; omega
    simp [term, hx t this]

/-- **`igr:thm:chain`(i), sufficiency**: positive pivots give `𝒬 < 0` on every nonzero
finitely supported round trip. -/
theorem Qform_neg_of_hseq_pos (hq0 : 0 < q) (hq1 : q < 1) (hlam : ∀ n, 0 < lam n)
    (h : ∀ n, 0 < hseq (diag q lam) (offd α q θ lam) n) (x : ℕ → ℝ) (N : ℕ)
    (hx : ∀ t, N < t → x t = 0) :
    Qform α q θ lam x ≤ 0 ∧ (x ≠ 0 → Qform α q θ lam x < 0) := by
  have hd : ∀ n, 0 < diag q lam n := fun n => div_pos (pow_pos hq0 _) (hlam n)
  have hp : ∀ n, 0 < piv (diag q lam) (offd α q θ lam) n := fun n => by
    have := h n
    unfold hseq at this
    exact (div_pos_iff_of_pos_right (hd n)).mp this
  have hl : ∀ n, lam n ≠ 0 := fun n => (hlam n).ne'
  have J0 := J_pos_of_piv_pos (diag q lam) (offd α q θ lam) (disp α θ lam x) N
    fun t _ => hp t
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [Qform_of_support hl x N hx]
  refine ⟨neg_nonpos.mpr (mul_nonneg h1q.le J0.1), fun hne => ?_⟩
  refine neg_neg_of_pos (mul_pos h1q (lt_of_le_of_ne J0.1 fun e => hne ?_))
  have m0 := J0.2 e.symm
  have om : ∀ t ≤ N, omg α θ lam x t = 0 := by
    intro t ht
    cases t with
    | zero => rfl
    | succ t =>
      show α * disp α θ lam x t = 0
      rw [m0 t (by omega), mul_zero]
  funext t
  rcases le_or_gt t N with ht | ht
  · have := m0 t ht
    unfold disp at this
    rw [om t ht, mul_zero, zero_sub, neg_eq_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (hl t)
  · exact hx t ht

/-- **`igr:thm:chain`(i), necessity**: at the first nonpositive `h` there is a profitable round
trip supported on one more batch. -/
theorem exists_profitable (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (hθ : ∀ n, 0 < θ n)
    (hlam : ∀ n, 0 < lam n) (n : ℕ)
    (hpos : ∀ t < n, 0 < hseq (diag q lam) (offd α q θ lam) t)
    (hn : hseq (diag q lam) (offd α q θ lam) n ≤ 0) :
    ∃ x : ℕ → ℝ, (∀ t, n + 1 < t → x t = 0) ∧ 0 < Qform α q θ lam x := by
  have hd : ∀ n, 0 < diag q lam n := fun n => div_pos (pow_pos hq0 _) (hlam n)
  have ho : ∀ n, 0 < offd α q θ lam n := fun n =>
    div_pos (mul_pos (mul_pos (pow_pos hq0 _) hα) (hθ _)) (mul_pos two_pos (hlam _))
  have hl : ∀ n, lam n ≠ 0 := fun n => (hlam n).ne'
  have hp : ∀ t < n, 0 < piv (diag q lam) (offd α q θ lam) t := fun t ht =>
    (div_pos_iff_of_pos_right (hd t)).mp (hpos t ht)
  have hpn : piv (diag q lam) (offd α q θ lam) n ≤ 0 := by
    by_contra hc
    exact absurd hn (not_le.mpr (div_pos (not_le.mp hc) (hd n)))
  obtain ⟨m, hm⟩ := exists_J_neg _ _ hd ho n hp hpn
  set x : ℕ → ℝ := fun t => if t ≤ n + 1 then ordersOf α θ lam m t else 0 with hx
  have sup : ∀ t, n + 1 < t → x t = 0 := fun t ht => ite_eq_right (by omega)
  refine ⟨x, sup, ?_⟩
  have e := disp_of_orders (α := α) (θ := θ) hl m x (n + 1) fun t ht => ite_eq_left ht
  rw [Qform_of_support hl x (n + 1) sup, J_congr _ _ (n + 1) e]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hq1) hm)

/-- **`igr:thm:chain`(i)**: `𝒬 ≤ 0` on all finitely supported round trips iff `h_t > 0`. -/
theorem no_round_trip_iff (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (hθ : ∀ n, 0 < θ n)
    (hlam : ∀ n, 0 < lam n) :
    (∀ x : ℕ → ℝ, (∃ N, ∀ t, N < t → x t = 0) → Qform α q θ lam x ≤ 0) ↔
      ∀ n, 0 < hseq (diag q lam) (offd α q θ lam) n := by
  classical
  constructor
  · intro H
    by_contra hc
    have ex : ∃ n, hseq (diag q lam) (offd α q θ lam) n ≤ 0 := by
      obtain ⟨n, hn⟩ := not_forall.mp hc
      exact ⟨n, not_lt.mp hn⟩
    obtain ⟨x, sup, pos⟩ := exists_profitable hα hq0 hq1 hθ hlam (Nat.find ex)
      (fun t ht => not_le.mp (Nat.find_min ex ht)) (Nat.find_spec ex)
    exact absurd (H x ⟨_, sup⟩) (not_le.mpr pos)
  · rintro h x ⟨N, hx⟩
    exact (Qform_neg_of_hseq_pos hq0 hq1 hlam h x N hx).1

/-- **`igr:thm:chain`(ii)**: the certificate `igr:eq:super` gives `𝒬 < 0` for every nonzero
sequence whose series converges. -/
theorem Qform_neg_of_certificate (hq0 : 0 < q) (hq1 : q < 1) (hlam : ∀ n, 0 < lam n)
    (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (h1 : ∀ n, q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1) < 1)
    (h2 : ∀ n, θ n ^ 2 / (4 * (1 - q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1))) ≤ w n)
    (x : ℕ → ℝ) (hs : Summable (term α q θ lam x)) :
    Qform α q θ lam x ≤ 0 ∧ (x ≠ 0 → Qform α q θ lam x < 0) := by
  set V : ℕ → ℝ := fun n => q ^ n * (w n / lam n) * omg α θ lam x n ^ 2 with hV
  set slack : ℕ → ℝ := fun n => V n - V (n + 1) - term α q θ lam x n with hslack
  have key : ∀ n, 0 ≤ slack n ∧ (omg α θ lam x n = 0 → x n ≠ 0 → 0 < slack n) := by
    intro n
    set u := q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1) with hu
    set a := 1 - u with ha
    have a0 : 0 < a := sub_pos.mpr (h1 n)
    have ge : θ n ^ 2 / (4 * w n) ≤ a := by
      have := h2 n
      rw [div_le_iff₀ (mul_pos four_pos a0)] at this
      rw [div_le_iff₀ (mul_pos four_pos (hw n))]
      linarith
    have l0 := (hlam n).ne'
    have l1 := (hlam (n + 1)).ne'
    have w0 := (hw n).ne'
    set om := omg α θ lam x n with hom
    set mm := disp α θ lam x n with hmm
    have ex : x n = (θ n * om - mm) / lam n := by
      rw [hmm]; unfold disp; rw [← hom]; field_simp; ring
    have e : slack n = q ^ n / lam n *
        (w n * (om - θ n * mm / (2 * w n)) ^ 2 + (a - θ n ^ 2 / (4 * w n)) * mm ^ 2) := by
      have em : omg α θ lam x (n + 1) = α * mm := rfl
      simp only [hslack, hV, term, em, ← hom, ← hmm]
      rw [ex, ha, hu, pow_succ]
      field_simp
      ring
    have c0 : 0 < q ^ n / lam n := div_pos (pow_pos hq0 _) (hlam n)
    refine ⟨?_, fun o0 xne => ?_⟩
    · rw [e]
      exact mul_nonneg c0.le (add_nonneg (mul_nonneg (hw n).le (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr ge) (sq_nonneg _)))
    · have mne : mm ≠ 0 := by
        rw [hmm]; unfold disp; rw [← hom, o0, mul_zero, zero_sub, neg_ne_zero]
        exact mul_ne_zero l0 xne
      have e' : slack n = q ^ n / lam n * (a * mm ^ 2) := by
        rw [e, o0]; field_simp; ring
      rw [e']
      have : 0 < mm ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 mne))
      exact mul_pos c0 (mul_pos a0 this)
  have V0 : V 0 = 0 := by simp [hV, omg]
  have Vn : ∀ n, 0 ≤ V n := fun n =>
    mul_nonneg (mul_nonneg (pow_nonneg hq0.le _) (div_nonneg (hw n).le (hlam n).le))
      (sq_nonneg _)
  have tel : ∀ n, ∑ t ∈ Finset.range n, term α q θ lam x t =
      V 0 - V n - ∑ t ∈ Finset.range n, slack t := by
    intro n
    rw [← Finset.sum_range_sub' V, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by simp only [hslack]; ring
  have lim := hs.hasSum.tendsto_sum_nat
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have bound : ∀ c : ℝ, (∀ᶠ n in atTop, c ≤ ∑ t ∈ Finset.range n, slack t) →
      ∑' n, term α q θ lam x n ≤ -c := by
    intro c hc
    refine le_of_tendsto lim (hc.mono fun n hn => ?_)
    rw [tel n, V0]
    linarith [Vn n]
  refine ⟨?_, fun hne => ?_⟩
  · have := bound 0 (Eventually.of_forall fun n => Finset.sum_nonneg fun t _ => (key t).1)
    rw [neg_zero] at this
    exact mul_nonpos_of_nonneg_of_nonpos h1q.le this
  · classical
    have ex : ∃ n, x n ≠ 0 := Function.ne_iff.mp hne
    set s := Nat.find ex with hsdef
    have om : ∀ t ≤ s, omg α θ lam x t = 0 := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have xt : x t = 0 := not_not.mp (Nat.find_min ex (show t < s by omega))
        show α * (θ t * omg α θ lam x t - lam t * x t) = 0
        rw [ih (by omega), xt]; ring
    have pos := (key s).2 (om s le_rfl) (Nat.find_spec ex)
    have ev : ∀ᶠ n in atTop, slack s ≤ ∑ t ∈ Finset.range n, slack t := by
      filter_upwards [eventually_gt_atTop s] with n hn
      exact Finset.single_le_sum (fun t _ => (key t).1) (Finset.mem_range.mpr hn)
    have := bound _ ev
    exact mul_neg_of_pos_of_neg h1q (by linarith)

end Chain

/-! ## Part 3: the shape of the threshold -/

/-- The threshold `𝓛_c(y)` of `igr:lem:L`, with `φ = 1 - y` and `η = y / (N φ)`. -/
noncomputable def Lc (N c y : ℝ) : ℝ :=
  N * (1 - c * (1 - y)) * (1 - y / (N * (1 - y))) ^ 2 * (N - c * (N - 1) * (1 - y)) ^ 2 /
    ((1 - y) * y)

private theorem dom {N y : ℝ} (hN : 1 ≤ N) (h0 : 0 < y) (h1 : y < N / (N + 1)) :
    0 < 1 - y ∧ 0 < 1 - y / (N * (1 - y)) := by
  have hN0 : 0 < N := by linarith
  have h2 : y * (N + 1) < N := by rwa [lt_div_iff₀ (by linarith)] at h1
  have u : 0 < 1 - y := by nlinarith
  refine ⟨u, ?_⟩
  rw [sub_pos, div_lt_one (mul_pos hN0 u)]
  nlinarith

private theorem B_ge_one {N c y : ℝ} (hN : 1 ≤ N) (hc0 : 0 < c) (hc1 : c ≤ 1) (h0 : 0 < y)
    (_hu : 0 < 1 - y) : 1 ≤ N - c * (N - 1) * (1 - y) := by
  have h1 : c * (1 - y) ≤ 1 := by nlinarith
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ N - 1 by linarith)
  nlinarith

private theorem poly_ineq {s : ℝ} (hs : 1 ≤ s) :
    s ^ 2 * (3 * s ^ 2 - s - 1) ^ 2 < 4 * (s ^ 2 - s + 1) ^ 5 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ s = 1 + x := ⟨s - 1, by linarith, by ring⟩
  have e : 4 * ((1 + x) ^ 2 - (1 + x) + 1) ^ 5 - (1 + x) ^ 2 * (3 * (1 + x) ^ 2 - (1 + x) - 1) ^ 2
      = 3 + 8 * x + 8 * x ^ 2 + 18 * x ^ 3 + 80 * x ^ 4 + 156 * x ^ 5 + 171 * x ^ 6 +
        120 * x ^ 7 + 60 * x ^ 8 + 20 * x ^ 9 + 4 * x ^ 10 := by ring
  have : 0 < 3 + 8 * x + 8 * x ^ 2 + 18 * x ^ 3 + 80 * x ^ 4 + 156 * x ^ 5 + 171 * x ^ 6 +
      120 * x ^ 7 + 60 * x ^ 8 + 20 * x ^ 9 + 4 * x ^ 10 := by positivity
  linarith

/-- Derivative of `𝓛_c`. -/
private noncomputable def Ld (N c y : ℝ) : ℝ :=
  Lc N c y * (-(1 - c) / (y * (1 - c * (1 - y))) - 2 / (N * (1 - y) ^ 2 * (1 - y / (N * (1 - y))))
    + 2 * c * (N - 1) / (N - c * (N - 1) * (1 - y)) + 1 / (1 - y))

private theorem log_deriv_form {N c y u A e B : ℝ} (hN : N ≠ 0) (hu : u ≠ 0) (hy : y ≠ 0)
    (he : e ≠ 0) (hB : B ≠ 0) (hA : A ≠ 0) (eA : A = 1 - c * u) (eu : u = 1 - y) :
    (((N * c * e ^ 2 + N * A * (((2 : ℕ) : ℝ) * e ^ (2 - 1) * -(1 / (N * u ^ 2)))) * B ^ 2 +
          N * A * e ^ 2 * (((2 : ℕ) : ℝ) * B ^ (2 - 1) * (c * (N - 1)))) * (u * y) -
        N * A * e ^ 2 * B ^ 2 * (-1 * y + u * 1)) / (u * y) ^ 2 =
      N * A * e ^ 2 * B ^ 2 / (u * y) *
        (-(1 - c) / (y * A) - 2 / (N * u ^ 2 * e) + 2 * c * (N - 1) / B + 1 / u) := by
  have key : -(1 - c) / (y * A) = c / A - 1 / y := by
    field_simp
    rw [eA, eu]; ring
  rw [key]
  norm_num
  field_simp
  ring

private theorem hasDerivAt_Lc {N c y : ℝ} (hN : 1 ≤ N) (hc0 : 0 < c) (hc1 : c ≤ 1) (h0 : 0 < y)
    (h1 : y < N / (N + 1)) : HasDerivAt (Lc N c) (Ld N c y) y := by
  obtain ⟨u0, e0⟩ := dom hN h0 h1
  have B1 := B_ge_one hN hc0 hc1 h0 u0
  have hN0 : N ≠ 0 := by
    have : 0 < N := by linarith
    exact this.ne'
  have a0 : 1 - c * (1 - y) ≠ 0 := by
    have : 0 < 1 - c * (1 - y) := by nlinarith
    exact this.ne'
  have hu : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 1
  have ha : HasDerivAt (fun t : ℝ => N * (1 - c * (1 - t))) (N * c) y := by
    refine (((hu.const_mul c).const_sub 1).const_mul N).congr_deriv ?_
    ring
  have hnu : HasDerivAt (fun t : ℝ => N * (1 - t)) (-N) y := by
    refine (hu.const_mul N).congr_deriv ?_; ring
  have he : HasDerivAt (fun t : ℝ => 1 - t / (N * (1 - t))) (-(1 / (N * (1 - y) ^ 2))) y := by
    have := ((hasDerivAt_id y).div hnu (mul_ne_zero hN0 u0.ne')).const_sub 1
    refine this.congr_deriv ?_
    simp only [id_eq]
    have := u0.ne'
    field_simp
    ring
  have hB : HasDerivAt (fun t : ℝ => N - c * (N - 1) * (1 - t)) (c * (N - 1)) y := by
    refine ((hu.const_mul (c * (N - 1))).const_sub N).congr_deriv ?_
    ring
  have hden : HasDerivAt (fun t : ℝ => (1 - t) * t) (-1 * y + (1 - y) * 1) y :=
    hu.mul (hasDerivAt_id y)
  have := ((ha.mul (he.pow 2)).mul (hB.pow 2)).div hden (mul_ne_zero u0.ne' h0.ne')
  refine this.congr_deriv ?_
  unfold Ld Lc
  simp only [Pi.mul_apply, Pi.pow_apply]
  have h5 : N - c * (N - 1) * (1 - y) ≠ 0 := by
    have : 0 < N - c * (N - 1) * (1 - y) := by linarith
    exact this.ne'
  exact log_deriv_form hN0 u0.ne' h0.ne' e0.ne' h5 a0 rfl rfl

private theorem Lc_pos {N c y : ℝ} (hN : 1 ≤ N) (hc0 : 0 < c) (hc1 : c ≤ 1) (h0 : 0 < y)
    (h1 : y < N / (N + 1)) : 0 < Lc N c y := by
  obtain ⟨u0, e0⟩ := dom hN h0 h1
  have B1 := B_ge_one hN hc0 hc1 h0 u0
  have a0 : 0 < 1 - c * (1 - y) := by nlinarith
  unfold Lc
  exact div_pos (mul_pos (mul_pos (mul_pos (by linarith) a0) (pow_pos e0 _))
    (pow_pos (by linarith) _)) (mul_pos u0 h0)

set_option maxHeartbeats 1000000 in
-- a long chain of estimates in a large context
private theorem Ld_neg {N c y : ℝ} (hN : 1 ≤ N) (hc0 : 0 < c) (hc1 : c ≤ 1) (h0 : 0 < y)
    (h1 : y < N / (N + 1)) (hL : Lc N c y < c ^ 2) : Ld N c y < 0 := by
  have hp := Lc_pos hN hc0 hc1 h0 h1
  obtain ⟨u0, e0⟩ := dom hN h0 h1
  have B1 := B_ge_one hN hc0 hc1 h0 u0
  have hN0 : 0 < N := by linarith
  unfold Ld
  refine mul_neg_of_pos_of_neg hp ?_
  set e := 1 - y / (N * (1 - y)) with hedef
  set B := N - c * (N - 1) * (1 - y) with hBdef
  set φ := 1 - y with hφ
  have φ1 : φ < 1 := by rw [hφ]; linarith
  have B0 : 0 < B := by linarith
  have a0 : 0 < 1 - c * φ := by nlinarith
  -- `N e² B² < φ`
  have key : N * e ^ 2 * B ^ 2 < φ := by
    have a1 : c * y ≤ 1 - c * φ := by rw [hφ]; nlinarith
    have eL : Lc N c y = N * e ^ 2 * B ^ 2 / φ * ((1 - c * φ) / y) := by
      unfold Lc
      rw [← hφ, ← hBdef]
      have e1 : y / (N * φ) = 1 - e := by rw [hedef]; ring
      rw [e1, sub_sub_cancel]
      field_simp
    have X0 : 0 ≤ N * e ^ 2 * B ^ 2 / φ :=
      div_nonneg (mul_nonneg (mul_nonneg hN0.le (sq_nonneg _)) (sq_nonneg _)) u0.le
    have a2 : c ≤ (1 - c * φ) / y := by
      rw [le_div_iff₀ h0]; exact a1
    have a3 : N * e ^ 2 * B ^ 2 / φ * c < c * 1 * c := by
      have := mul_le_mul_of_nonneg_left a2 X0
      rw [← eL] at this
      nlinarith
    have a4 : N * e ^ 2 * B ^ 2 / φ < c := by
      have := lt_of_mul_lt_mul_right (by simpa using a3 : _ * c < c * c) hc0.le
      exact this
    have a5 : N * e ^ 2 * B ^ 2 / φ < 1 := lt_of_lt_of_le a4 hc1
    rwa [div_lt_one u0] at a5
  set s := sqrt N with hsdef
  have s2 : s ^ 2 = N := sq_sqrt hN0.le
  have s1 : 1 ≤ s := by
    rw [hsdef]; exact le_sqrt_of_sq_le (by simpa using hN)
  have s0 : 0 < s := by linarith
  set w := s ^ 2 - s + 1 with hwdef
  have w0 : 0 < w := by nlinarith
  -- `φ w < 1`
  have φw : φ * w < 1 := by
    have h2 : N * e ^ 2 < 1 := by
      have : N * e ^ 2 * 1 ≤ N * e ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ B1) (mul_nonneg hN0.le (sq_nonneg _))
      linarith
    have h3 : s * e < 1 := by
      have : (s * e) ^ 2 < 1 := by rw [mul_pow, s2]; exact h2
      exact (sq_lt_one_iff₀ (mul_nonneg s0.le e0.le)).mp this
    have h4 : e * (N * φ) = N * φ - y := by
      rw [hedef]; field_simp
    have h5 : s * (N * φ - y) < N * φ := by
      rw [← h4]
      have := mul_lt_mul_of_pos_right h3 (mul_pos hN0 u0)
      nlinarith
    have h6 : y = 1 - φ := by rw [hφ]; ring
    rw [h6, ← s2] at h5
    have h7 : s * (s ^ 2 * φ - (1 - φ) - s * φ) < 0 := by nlinarith
    have h8 : s ^ 2 * φ - (1 - φ) - s * φ < 0 := by
      by_contra hc
      exact absurd h7 (not_lt.mpr (mul_nonneg s0.le (not_lt.mp hc)))
    rw [hwdef]; nlinarith
  -- the polynomial estimate
  have est : s * sqrt φ ^ 3 * (2 * (N - 1) * φ + 1) < 2 := by
    have r2 : sqrt φ ^ 2 = φ := sq_sqrt u0.le
    have m0 : 0 ≤ 2 * (N - 1) * φ + 1 :=
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hN)) u0.le) zero_le_one
    have X0 : 0 ≤ s * sqrt φ ^ 3 * (2 * (N - 1) * φ + 1) :=
      mul_nonneg (mul_nonneg s0.le (pow_nonneg (sqrt_nonneg _) _)) m0
    have sq : (s * sqrt φ ^ 3 * (2 * (N - 1) * φ + 1)) ^ 2 =
        s ^ 2 * φ ^ 3 * (2 * (N - 1) * φ + 1) ^ 2 := by
      have : (sqrt φ ^ 3) ^ 2 = φ ^ 3 := by rw [← pow_mul, mul_comm, pow_mul, r2]
      rw [mul_pow, mul_pow, this]
    have lt4 : s ^ 2 * φ ^ 3 * (2 * (N - 1) * φ + 1) ^ 2 < 4 := by
      have φle : φ ≤ 1 / w := by rw [le_div_iff₀ w0]; exact φw.le
      have m1 : 2 * (N - 1) * φ + 1 ≤ (3 * s ^ 2 - s - 1) / w := by
        have h2 : 2 * (N - 1) * φ ≤ 2 * (N - 1) * (1 / w) :=
          mul_le_mul_of_nonneg_left φle (by linarith)
        have h3 : 2 * (N - 1) * (1 / w) + 1 = (3 * s ^ 2 - s - 1) / w := by
          rw [← s2]; field_simp; rw [hwdef]; ring
        linarith
      have m2 : s ^ 2 * φ ^ 3 * (2 * (N - 1) * φ + 1) ^ 2 ≤
          s ^ 2 * (1 / w) ^ 3 * ((3 * s ^ 2 - s - 1) / w) ^ 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0.le φle 3)
          (sq_nonneg _)) (pow_le_pow_left₀ m0 m1 2) (sq_nonneg _) ?_
        exact mul_nonneg (sq_nonneg _) (pow_nonneg (one_div_nonneg.mpr w0.le) _)
      have m3 : s ^ 2 * (1 / w) ^ 3 * ((3 * s ^ 2 - s - 1) / w) ^ 2 =
          s ^ 2 * (3 * s ^ 2 - s - 1) ^ 2 / w ^ 5 := by
        field_simp
      have m4 : s ^ 2 * (3 * s ^ 2 - s - 1) ^ 2 / w ^ 5 < 4 := by
        rw [div_lt_iff₀ (pow_pos w0 _), hwdef]
        exact poly_ineq s1
      linarith
    have : (s * sqrt φ ^ 3 * (2 * (N - 1) * φ + 1)) ^ 2 < 2 ^ 2 := by rw [sq]; linarith
    exact (pow_lt_pow_iff_left₀ X0 zero_le_two two_ne_zero).mp this
  -- `s e B < √φ`
  have seB : s * e * B < sqrt φ := by
    refine lt_sqrt_of_sq_lt ?_
    have : (s * e * B) ^ 2 = N * e ^ 2 * B ^ 2 := by rw [mul_pow, mul_pow, s2]
    rw [this]; exact key
  have T1 : -(1 - c) / (y * (1 - c * φ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg h0.le a0.le)
  have T3 : 2 * c * (N - 1) / B ≤ 2 * (N - 1) := by
    rw [div_le_iff₀ B0]
    have h2 : c * (N - 1) ≤ 1 * (N - 1) := mul_le_mul_of_nonneg_right hc1 (by linarith)
    have h3 : (N - 1) * 1 ≤ (N - 1) * B := mul_le_mul_of_nonneg_left B1 (by linarith)
    nlinarith
  have T2 : 2 * (N - 1) + 1 / φ < 2 / (N * φ ^ 2 * e) := by
    set r := sqrt φ with hr
    have r0 : 0 < r := sqrt_pos.mpr u0
    have r2 : r ^ 2 = φ := sq_sqrt u0.le
    have h2 : s * e < r := by
      have : s * e * 1 ≤ s * e * B := mul_le_mul_of_nonneg_left B1 (mul_nonneg s0.le e0.le)
      linarith
    have h3 : (2 * (N - 1) * φ + 1) * (N * φ * e) < 2 := by
      have h4 : N * φ * e = s * r ^ 2 * (s * e) := by rw [r2, ← s2]; ring
      have m0 : 0 ≤ 2 * (N - 1) * φ + 1 :=
        add_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hN)) u0.le) zero_le_one
      have h5 : s * r ^ 2 * (s * e) ≤ s * r ^ 2 * r :=
        mul_le_mul_of_nonneg_left h2.le (mul_nonneg s0.le (sq_nonneg _))
      have h6 := mul_le_mul_of_nonneg_left h5 m0
      rw [h4]
      have h7 : (2 * (N - 1) * φ + 1) * (s * r ^ 2 * r) = s * r ^ 3 * (2 * (N - 1) * φ + 1) := by
        ring
      linarith
    rw [lt_div_iff₀ (mul_pos (mul_pos hN0 (pow_pos u0 _)) e0)]
    have e2 : (2 * (N - 1) + 1 / φ) * (N * φ ^ 2 * e) = (2 * (N - 1) * φ + 1) * (N * φ * e) := by
      have := u0.ne'
      field_simp
    linarith
  linarith

/-- **`igr:lem:L`(i)**: below the level `c²` the threshold stays below it and decreases. -/
theorem Lc_strictly_decreasing {N c y₁ y₂ : ℝ} (hN : 1 ≤ N) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (h0 : 0 < y₁) (h12 : y₁ < y₂) (h2 : y₂ < N / (N + 1)) (hL : Lc N c y₁ < c ^ 2) :
    Lc N c y₂ < Lc N c y₁ := by
  have D : ∀ x ∈ Icc y₁ y₂, HasDerivAt (Lc N c) (Ld N c x) x := fun x hx =>
    hasDerivAt_Lc hN hc0 hc1 (h0.trans_le hx.1) (hx.2.trans_lt h2)
  have cont : ContinuousOn (Lc N c) (Icc y₁ y₂) := fun x hx =>
    (D x hx).continuousAt.continuousWithinAt
  have below : ∀ x ∈ Icc y₁ y₂, Lc N c x ≤ Lc N c y₁ := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f' := Ld N c)
      (B := fun _ => Lc N c y₁) (B' := fun _ => 0) cont
      (fun x hx => (D x (Ico_subset_Icc_self hx)).hasDerivWithinAt) le_rfl continuousOn_const
      (fun x _ => hasDerivWithinAt_const _ _ _) fun x hx e => ?_
    exact Ld_neg hN hc0 hc1 (h0.trans_le hx.1) (hx.2.trans h2) (by rw [e]; exact hL)
  have anti : StrictAntiOn (Lc N c) (Icc y₁ y₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) cont fun x hx => ?_
    rw [interior_Icc] at hx
    have hx' := Ioo_subset_Icc_self hx
    rw [(D x hx').deriv]
    exact Ld_neg hN hc0 hc1 (h0.trans hx.1) (hx.2.trans h2) ((below x hx').trans_lt hL)
  exact anti (left_mem_Icc.mpr h12.le) (right_mem_Icc.mpr h12.le) h12

/-- **`igr:lem:L`(ii)**: `𝓛_c(y) / c²` decreases in `c`. -/
theorem Lc_div_sq_antitone {N c c' y : ℝ} (hN : 1 ≤ N) (hc0 : 0 < c) (hcc : c ≤ c') (hc1 : c' ≤ 1)
    (h0 : 0 < y) (h1 : y < N / (N + 1)) : Lc N c' y / c' ^ 2 ≤ Lc N c y / c ^ 2 := by
  obtain ⟨u0, e0⟩ := dom hN h0 h1
  have hc0' : 0 < c' := hc0.trans_le hcc
  have B' := B_ge_one hN hc0' hc1 h0 u0
  have a' : 0 < 1 - c' * (1 - y) := by nlinarith
  have BB : N - c' * (N - 1) * (1 - y) ≤ N - c * (N - 1) * (1 - y) := by
    have := mul_le_mul_of_nonneg_right hcc (mul_nonneg (show 0 ≤ N - 1 by linarith) u0.le)
    nlinarith
  have aa : (1 - c' * (1 - y)) / c' ^ 2 ≤ (1 - c * (1 - y)) / c ^ 2 := by
    have h2 : c' * (1 - y) ≥ c * (1 - y) := mul_le_mul_of_nonneg_right hcc u0.le
    exact div_le_div₀ (by linarith) (by linarith) (pow_pos hc0 _)
      (pow_le_pow_left₀ hc0.le hcc 2)
  have form : ∀ d : ℝ, Lc N d y / d ^ 2 = (1 - d * (1 - y)) / d ^ 2 *
      (N - d * (N - 1) * (1 - y)) ^ 2 * (N * (1 - y / (N * (1 - y))) ^ 2 / ((1 - y) * y)) := by
    intro d; unfold Lc; ring
  rw [form, form]
  refine mul_le_mul_of_nonneg_right (mul_le_mul aa (pow_le_pow_left₀ (by linarith) BB 2)
    (sq_nonneg _) ?_) ?_
  · exact le_trans (div_nonneg a'.le (sq_nonneg _)) aa
  · exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg u0.le h0.le)

/-- **`igr:lem:L`(iii), `N ≥ 2`** (the estimate holds for every real `N ≥ 1`). -/
theorem Lc_ge_of_le {N c y : ℝ} (hN : 1 ≤ N) (hc0 : 0 < c) (hc1 : c ≤ 1) (h0 : 0 < y)
    (h1 : y < N / (N + 1)) (hy : y ≤ (N - sqrt N) / (N + 1 - sqrt N)) : c ≤ Lc N c y := by
  obtain ⟨u0, e0⟩ := dom hN h0 h1
  have B1 := B_ge_one hN hc0 hc1 h0 u0
  have hN0 : 0 < N := by linarith
  set s := sqrt N with hsdef
  have s2 : s ^ 2 = N := sq_sqrt hN0.le
  have s1 : 1 ≤ s := by
    rw [hsdef]; exact le_sqrt_of_sq_le (by simpa using hN)
  have s0 : 0 < s := by linarith
  have w0 : 0 < N + 1 - s := by nlinarith
  rw [le_div_iff₀ w0] at hy
  have h2 : y ≤ s * (s - 1) * (1 - y) := by rw [← s2] at hy; nlinarith
  have h3 : y / (N * (1 - y)) ≤ (s - 1) / s := by
    rw [div_le_div_iff₀ (mul_pos hN0 u0) s0, ← s2]
    have := mul_le_mul_of_nonneg_right h2 s0.le
    nlinarith
  have h4 : 1 / s ≤ 1 - y / (N * (1 - y)) := by
    have : (s - 1) / s = 1 - 1 / s := by field_simp
    linarith
  have h5 : 1 / N ≤ (1 - y / (N * (1 - y))) ^ 2 := by
    have := pow_le_pow_left₀ (one_div_nonneg.mpr s0.le) h4 2
    rwa [div_pow, one_pow, s2] at this
  have a1 : c * y ≤ 1 - c * (1 - y) := by nlinarith
  have a2 : c ≤ (1 - c * (1 - y)) / y := by rw [le_div_iff₀ h0]; exact a1
  have a3 : 1 ≤ (N - c * (N - 1) * (1 - y)) ^ 2 / (1 - y) := by
    rw [le_div_iff₀ u0, one_mul]
    have : (1:ℝ) ≤ (N - c * (N - 1) * (1 - y)) ^ 2 := one_le_pow₀ B1
    linarith
  have a4 : 1 ≤ N * (1 - y / (N * (1 - y))) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h5 hN0.le
    rwa [mul_one_div_cancel hN0.ne'] at this
  have eL : Lc N c y = (N * (1 - y / (N * (1 - y))) ^ 2) * ((1 - c * (1 - y)) / y) *
      ((N - c * (N - 1) * (1 - y)) ^ 2 / (1 - y)) := by
    unfold Lc
    generalize 1 - y / (N * (1 - y)) = e
    generalize 1 - c * (1 - y) = a
    generalize N - c * (N - 1) * (1 - y) = B
    generalize 1 - y = u
    ring
  have a5 : 0 ≤ (1 - c * (1 - y)) / y := le_trans hc0.le a2
  calc c = 1 * c * 1 := by ring
    _ ≤ Lc N c y := by
      rw [eL]
      exact mul_le_mul (mul_le_mul a4 a2 hc0.le (le_trans zero_le_one a4)) a3 zero_le_one
        (mul_nonneg (le_trans zero_le_one a4) a5)

/-- **`igr:lem:L`(iii), `N = 1`.** -/
theorem Lc_one_ge {q y : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (h0 : 0 < y) (h1 : y ≤ 1 / 5)
    (h2 : y ≤ sqrt (1 - q) / 2) : q ^ 3 ≤ Lc 1 q y := by
  have u0 : 0 < 1 - y := by linarith
  have y2 : y ^ 2 ≤ (1 - q) / 4 := by
    have := pow_le_pow_left₀ h0.le h2 2
    rw [div_pow, sq_sqrt (by linarith)] at this
    linarith
  have eL : Lc 1 q y = (1 - q * (1 - y)) * (1 - 2 * y) ^ 2 / ((1 - y) ^ 3 * y) := by
    have e : 1 - y / (1 * (1 - y)) = (1 - 2 * y) / (1 - y) := by
      rw [one_mul]; field_simp; ring
    unfold Lc
    rw [e]
    field_simp
    ring
  rw [eL, le_div_iff₀ (mul_pos (pow_pos u0 _) h0)]
  have c3 : 0.312 ≤ (1 - y) ^ 3 - y := by
    have := pow_le_pow_left₀ (show (0:ℝ) ≤ 4 / 5 by norm_num) (show (4:ℝ) / 5 ≤ 1 - y by linarith) 3
    norm_num at this ⊢
    linarith
  have sq : (1 - y) ^ 3 - y ≤ (1 - 2 * y) ^ 2 := by
    have e : (1 - 2 * y) ^ 2 = (1 - y) ^ 3 - y + y ^ 2 + y ^ 3 := by ring
    linarith [sq_nonneg y, pow_nonneg h0.le 3]
  have a0 : 0 ≤ 1 - q * (1 - y) := by nlinarith
  have step := mul_le_mul_of_nonneg_left sq a0
  have q3 : q ^ 3 ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have h3 : q ^ 3 * ((1 - y) ^ 3 * y) ≤ q * ((1 - y) ^ 3 * y) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg u0.le _) h0.le)
    calc q ^ 3 ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by norm_num)
      _ = q := pow_one q
  have h4 : q * ((1 - y) ^ 3 * y) ≤ (1 - q * (1 - y)) * ((1 - y) ^ 3 - y) := by
    have e : (1 - q * (1 - y)) * ((1 - y) ^ 3 - y) - q * ((1 - y) ^ 3 * y) =
        (1 - q) * ((1 - y) ^ 3 - y) - q * y ^ 2 := by ring
    have h5 := mul_le_mul_of_nonneg_left c3 (show 0 ≤ 1 - q by linarith)
    have h6 : q * y ^ 2 ≤ y ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hq1.le
    have h7 : y ^ 2 ≤ (1 - q) * 0.312 := by
      have : (1 - q) / 4 ≤ (1 - q) * 0.312 := by
        have : 0 ≤ 1 - q := by linarith
        norm_num; linarith
      linarith
    linarith
  linarith

/-! ## Part 4: solutions of `jbs:eq:path` -/

/-- A solution of the transition system `jbs:eq:path` with Bayes-consistent prices.
`g 0` is the prior gap, `z n = b_n / N`, and `iot` is `ι`. -/
structure Path (α q S iot τ : ℝ) (N : ℕ) (g z lam A : ℕ → ℝ) : Prop where
  α_pos : 0 < α
  α_le : α ≤ 1
  q_pos : 0 < q
  q_lt : q < 1
  S_pos : 0 < S
  iot_nonneg : 0 ≤ iot
  τ_pos : 0 < τ
  N_pos : 1 ≤ N
  g0_pos : 0 < g 0
  z_pos : ∀ n, 0 < z n
  A_nonneg : ∀ n, 0 ≤ A n
  price : ∀ n, lam n = N * z n * (α ^ 2 * g n + iot) /
    ((N * z n) ^ 2 * (α ^ 2 * g n + iot) + S)
  gap : ∀ n, g (n + 1) = (α ^ 2 * g n + iot) * S /
    ((N * z n) ^ 2 * (α ^ 2 * g n + iot) + S)
  value : ∀ n, A n = (1 - lam n * (N * z n) * ((N - 1) / N)) * z n - (lam n + τ) * z n ^ 2 +
    q * α ^ 2 * A (n + 1) * (g (n + 1) / (α ^ 2 * g n + iot)) ^ 2
  foc : ∀ n, 2 * (lam n + τ - q * α ^ 2 * lam n ^ 2 * A (n + 1)) * z n =
    (1 - lam n * (N * z n) * ((N - 1) / N)) * (1 - 2 * (q * α ^ 2) * lam n * A (n + 1))

/-- `γ_t = α² g_{t-1} + ι`. -/
def gam (α iot : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ := α ^ 2 * g n + iot

/-- `φ_t = g_t / γ_t`. -/
noncomputable def phi (α iot : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ := g (n + 1) / gam α iot g n

/-- `y_t = 1 - φ_t`. -/
noncomputable def yy (α iot : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ := 1 - phi α iot g n

/-- `θ_t = 1 - y_t (N-1)/N`. -/
noncomputable def th (α iot : ℝ) (N : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - yy α iot g n * ((N - 1) / N)

/-- `ϑ_{t+1} = α² g_t / γ_{t+1}`. -/
noncomputable def vth (α iot : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  α ^ 2 * g (n + 1) / gam α iot g (n + 1)

/-- `r_t = 2 τ z_t / φ_t`. -/
noncomputable def rr (α iot τ : ℝ) (g z : ℕ → ℝ) (n : ℕ) : ℝ := 2 * τ * z n / phi α iot g n

/-- `η_t = y_t / (N φ_t)`. -/
noncomputable def et (α iot : ℝ) (N : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  yy α iot g n / (N * phi α iot g n)

/-- `ψ_t = 2 c₁ λ_t A_{t+1}`. -/
def ps (α q : ℝ) (lam A : ℕ → ℝ) (n : ℕ) : ℝ := 2 * (q * α ^ 2) * lam n * A (n + 1)

/-- `ρ_t = q ϑ_{t+1} θ_{t+1} φ_t / φ_{t+1}`. -/
noncomputable def rho (α q iot : ℝ) (N : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  q * vth α iot g n * th α iot N g (n + 1) * phi α iot g n / phi α iot g (n + 1)

/-- The point `y_S` with `ρ = 1`. -/
noncomputable def yS (N c y : ℝ) : ℝ := N * (1 - c * (1 - y)) / (N - (N - 1) * c * (1 - y))

namespace Path

variable {α q S iot τ : ℝ} {N : ℕ} {g z lam A : ℕ → ℝ}

theorem N_real (P : Path α q S iot τ N g z lam A) : (1:ℝ) ≤ N := by exact_mod_cast P.N_pos

theorem g_pos (P : Path α q S iot τ N g z lam A) : ∀ n, 0 < g n := by
  intro n
  induction n with
  | zero => exact P.g0_pos
  | succ n ih =>
    have hg : 0 < α ^ 2 * g n + iot :=
      add_pos_of_pos_of_nonneg (mul_pos (pow_pos P.α_pos _) ih) P.iot_nonneg
    rw [P.gap n]
    exact div_pos (mul_pos hg P.S_pos)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hg.le) P.S_pos)

theorem gam_pos (P : Path α q S iot τ N g z lam A) (n : ℕ) : 0 < gam α iot g n :=
  add_pos_of_pos_of_nonneg (mul_pos (pow_pos P.α_pos _) (P.g_pos n)) P.iot_nonneg

/-- Bayes identities: `φ`, `y = λ b`, `λ = b g'/S`, `b² γ φ = S y`. -/
theorem bayes (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    0 < phi α iot g n ∧ 0 < yy α iot g n ∧ yy α iot g n = lam n * (N * z n) ∧
      lam n = N * z n * g (n + 1) / S ∧
      (N * z n) ^ 2 * gam α iot g n * phi α iot g n = S * yy α iot g n := by
  have hg := P.gam_pos n
  have hb : 0 < (N:ℝ) * z n := mul_pos (by linarith [P.N_real]) (P.z_pos n)
  have hD : 0 < (N * z n) ^ 2 * gam α iot g n + S :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hg.le) P.S_pos
  have e1 : phi α iot g n = S / ((N * z n) ^ 2 * gam α iot g n + S) := by
    unfold phi
    rw [P.gap n]
    change gam α iot g n * S / ((N * z n) ^ 2 * gam α iot g n + S) / gam α iot g n = _
    have := hg.ne'
    field_simp
  have e2 : yy α iot g n =
      (N * z n) ^ 2 * gam α iot g n / ((N * z n) ^ 2 * gam α iot g n + S) := by
    unfold yy
    rw [e1, one_sub_div hD.ne', add_sub_cancel_right]
  have el : lam n = N * z n * gam α iot g n / ((N * z n) ^ 2 * gam α iot g n + S) := P.price n
  refine ⟨by rw [e1]; exact div_pos P.S_pos hD,
    by rw [e2]; exact div_pos (mul_pos (pow_pos hb _) hg) hD, ?_, ?_, ?_⟩
  · rw [e2, el]; ring
  · have eg : g (n + 1) = gam α iot g n * S / ((N * z n) ^ 2 * gam α iot g n + S) := P.gap n
    have := P.S_pos.ne'
    rw [el, eg]
    field_simp
  · rw [e1, e2]; ring

/-- **`igr:lem:id`(a)**, with `θ = φ + y/N`. -/
theorem lemma_a (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    th α iot N g n = phi α iot g n + yy α iot g n / N ∧
      ps α q lam A n = 1 - et α iot N g n - rr α iot τ g z n ∧
      2 * lam n * A n = th α iot N g n * (phi α iot g n - 2 * τ * z n) := by
  obtain ⟨φ0, _, ey, _, _⟩ := P.bayes n
  have hN : (N:ℝ) ≠ 0 := by
    have := P.N_real
    exact (show (0:ℝ) < N by linarith).ne'
  have hz := (P.z_pos n).ne'
  have eθ : th α iot N g n = phi α iot g n + yy α iot g n / N := by
    unfold th yy
    field_simp
    ring
  have elz : lam n * z n = yy α iot g n / N := by rw [ey]; field_simp
  have eθ' : 1 - lam n * (N * z n) * ((N - 1) / N) = th α iot N g n := by
    unfold th; rw [ey]
  have ephi : g (n + 1) / (α ^ 2 * g n + iot) = phi α iot g n := rfl
  have F := P.foc n
  rw [eθ', eθ] at F
  have V := P.value n
  rw [eθ', eθ, ephi] at V
  have main : ps α q lam A n * phi α iot g n =
      phi α iot g n - yy α iot g n / N - 2 * τ * z n := by
    unfold ps
    linear_combination F + (2 * q * α ^ 2 * lam n * A (n + 1) * 1 -
      2 * q * α ^ 2 * lam n * A (n + 1) * 0 - 2) * elz
  refine ⟨eθ, ?_, ?_⟩
  · have := φ0.ne'
    unfold et rr
    field_simp
    have h2 : (N:ℝ) * (ps α q lam A n * phi α iot g n) =
        N * phi α iot g n - yy α iot g n - N * (2 * τ * z n) := by
      rw [main]; field_simp
    linear_combination h2
  · rw [eθ]
    have e2 : lam n * z n = yy α iot g n / N := elz
    have hps : ps α q lam A n = 2 * (q * α ^ 2) * lam n * A (n + 1) := rfl
    linear_combination (2 * lam n) * V +
      (2 * (phi α iot g n + yy α iot g n / N) - 2 * (lam n * z n + yy α iot g n / N)
        - 2 * τ * z n) * e2 +
      (phi α iot g n) * main - (phi α iot g n) ^ 2 * hps

/-- Signs on a solution: `r ∈ (0, 1-η]`, `η > 0`, `y < N/(N+1)`. -/
theorem signs (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    0 < rr α iot τ g z n ∧ 0 < et α iot N g n ∧
      rr α iot τ g z n ≤ 1 - et α iot N g n ∧ rr α iot τ g z n < 1 ∧
      yy α iot g n < N / (N + 1) ∧ 0 < lam n := by
  obtain ⟨φ0, y0, ey, el, _⟩ := P.bayes n
  have hN0 : (0:ℝ) < N := by linarith [P.N_real]
  have r0 : 0 < rr α iot τ g z n :=
    div_pos (mul_pos (mul_pos two_pos P.τ_pos) (P.z_pos n)) φ0
  have e0 : 0 < et α iot N g n := div_pos y0 (mul_pos hN0 φ0)
  have l0 : 0 < lam n := by
    rw [el]; exact div_pos (mul_pos (mul_pos hN0 (P.z_pos n)) (P.g_pos _)) P.S_pos
  have ps0 : 0 ≤ ps α q lam A n :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (mul_nonneg P.q_pos.le (sq_nonneg _))) l0.le) (P.A_nonneg _)
  have h := (P.lemma_a n).2.1
  have le : rr α iot τ g z n ≤ 1 - et α iot N g n := by linarith
  refine ⟨r0, e0, le, by linarith, ?_, l0⟩
  have e1 : et α iot N g n < 1 := by linarith
  unfold et at e1
  rw [div_lt_one (mul_pos hN0 φ0)] at e1
  rw [lt_div_iff₀ (by linarith)]
  have : phi α iot g n = 1 - yy α iot g n := by unfold yy; ring
  rw [this] at e1
  linarith

theorem th_pos (P : Path α q S iot τ N g z lam A) (n : ℕ) : 0 < th α iot N g n := by
  obtain ⟨φ0, y0, _⟩ := P.bayes n
  rw [(P.lemma_a n).1]
  exact add_pos φ0 (div_pos y0 (by linarith [P.N_real]))

/-- **`igr:lem:id`(b)**. -/
theorem lemma_b (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    lam n = N * (2 * τ * z n) * g (n + 1) / (2 * τ * S) ∧
      rr α iot τ g z n ^ 2 = 4 * τ ^ 2 * S * yy α iot g n /
        (N ^ 2 * gam α iot g n * phi α iot g n ^ 3) := by
  obtain ⟨φ0, _, _, el, eb⟩ := P.bayes n
  have hN : (N:ℝ) ≠ 0 := (show (0:ℝ) < N by linarith [P.N_real]).ne'
  have := P.τ_pos.ne'
  have := P.S_pos.ne'
  have := (P.gam_pos n).ne'
  have := φ0.ne'
  refine ⟨by rw [el]; field_simp, ?_⟩
  have h : 4 * τ ^ 2 * S * yy α iot g n =
      4 * τ ^ 2 * ((N * z n) ^ 2 * gam α iot g n * phi α iot g n) := by rw [eb]; ring
  rw [h]
  unfold rr
  field_simp
  ring

/-- `c₁ λ_t / λ_{t+1}` and the second formula of **`igr:lem:id`(c)**. -/
theorem recursion (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    ps α q lam A n * rr α iot τ g z (n + 1) =
      rho α q iot N g n * rr α iot τ g z n * (1 - rr α iot τ g z (n + 1)) := by
  obtain ⟨φ0, _, _, el, _⟩ := P.bayes n
  obtain ⟨φ1, _, _, el1, _⟩ := P.bayes (n + 1)
  have a1 := (P.lemma_a (n + 1)).2.2
  have hN : (N:ℝ) ≠ 0 := (show (0:ℝ) < N by linarith [P.N_real]).ne'
  have S0 := P.S_pos.ne'
  have g1 := (P.g_pos (n + 1)).ne'
  have z0 := (P.z_pos n).ne'
  have z1 := (P.z_pos (n + 1)).ne'
  have G1 := (P.gam_pos (n + 1)).ne'
  have l1 := (P.signs (n + 1)).2.2.2.2.2.ne'
  have eg2 : g (n + 1 + 1) = phi α iot g (n + 1) * gam α iot g (n + 1) := by
    unfold phi; field_simp
  have eA : A (n + 1) = th α iot N g (n + 1) *
      (phi α iot g (n + 1) - 2 * τ * z (n + 1)) / (2 * lam (n + 1)) := by
    rw [← a1]; field_simp
  have key : lam n / lam (n + 1) =
      z n * g (n + 1) / (z (n + 1) * (phi α iot g (n + 1) * gam α iot g (n + 1))) := by
    rw [el, el1, eg2]
    have := φ1.ne'
    field_simp
  have eps : ps α q lam A n = q * α ^ 2 * (lam n / lam (n + 1)) *
      (th α iot N g (n + 1) * (phi α iot g (n + 1) - 2 * τ * z (n + 1))) := by
    unfold ps
    rw [eA]
    ring
  rw [eps, key]
  have := φ0.ne'
  have := φ1.ne'
  unfold rho vth rr
  field_simp

/-- **`igr:lem:id`(c)**, `ψ_t > 0` and `0 < r_t`. -/
theorem rho_pos (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    0 < rho α q iot N g n ∧ 0 < ps α q lam A n := by
  obtain ⟨φ0, _⟩ := P.bayes n
  obtain ⟨φ1, _⟩ := P.bayes (n + 1)
  have v0 : 0 < vth α iot g n :=
    div_pos (mul_pos (pow_pos P.α_pos _) (P.g_pos _)) (P.gam_pos _)
  have r0 : 0 < rho α q iot N g n :=
    div_pos (mul_pos (mul_pos (mul_pos P.q_pos v0) (P.th_pos _)) φ0) φ1
  refine ⟨r0, ?_⟩
  have s0 := P.signs n
  have s1 := P.signs (n + 1)
  have h := P.recursion n
  have rhs : 0 < rho α q iot N g n * rr α iot τ g z n * (1 - rr α iot τ g z (n + 1)) :=
    mul_pos (mul_pos r0 s0.1) (by linarith [s1.2.2.2.1])
  rw [← h] at rhs
  exact pos_of_mul_pos_left rhs s1.1.le

/-- **`igr:lem:id`(c)**, first formula: `4 κ_t = (1+η_{t+1}) ψ_t / (1 - r_{t+1})`. -/
theorem four_kappa (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    4 * (q * α ^ 2 * th α iot N g (n + 1) ^ 2 * lam n / (4 * lam (n + 1))) =
      (1 + et α iot N g (n + 1)) * (1 - et α iot N g n - rr α iot τ g z n) /
        (1 - rr α iot τ g z (n + 1)) := by
  obtain ⟨φ1, _⟩ := P.bayes (n + 1)
  have s1 := P.signs (n + 1)
  have r1 : 1 - rr α iot τ g z (n + 1) ≠ 0 := (show 0 < 1 - rr α iot τ g z (n + 1) by
    linarith [s1.2.2.2.1]).ne'
  have l1 := s1.2.2.2.2.2.ne'
  have hN : (N:ℝ) ≠ 0 := (show (0:ℝ) < N by linarith [P.N_real]).ne'
  have a1 := (P.lemma_a (n + 1)).2.2
  have eθ : th α iot N g (n + 1) =
      phi α iot g (n + 1) * (1 + et α iot N g (n + 1)) := by
    rw [(P.lemma_a (n + 1)).1]; unfold et; have := φ1.ne'; field_simp
  have er : phi α iot g (n + 1) - 2 * τ * z (n + 1) =
      phi α iot g (n + 1) * (1 - rr α iot τ g z (n + 1)) := by
    unfold rr; have := φ1.ne'; field_simp
  have eA : A (n + 1) = th α iot N g (n + 1) *
      (phi α iot g (n + 1) * (1 - rr α iot τ g z (n + 1))) / (2 * lam (n + 1)) := by
    rw [← er, ← a1]; field_simp
  rw [← (P.lemma_a n).2.1, eq_div_iff r1]
  unfold ps
  rw [eA, eθ]
  field_simp

/-- **`igr:lem:id`(c)**, third formula. -/
theorem rr_ratio (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    (rr α iot τ g z (n + 1) / rr α iot τ g z n) ^ 2 =
      yy α iot g (n + 1) / yy α iot g n * (vth α iot g n / α ^ 2) *
        (phi α iot g n ^ 2 / phi α iot g (n + 1) ^ 3) := by
  obtain ⟨φ0, y0, _⟩ := P.bayes n
  obtain ⟨φ1, _⟩ := P.bayes (n + 1)
  rw [div_pow, (P.lemma_b n).2, (P.lemma_b (n + 1)).2]
  have hN : (N:ℝ) ≠ 0 := (show (0:ℝ) < N by linarith [P.N_real]).ne'
  have := P.τ_pos.ne'
  have := P.S_pos.ne'
  have := P.α_pos.ne'
  have := y0.ne'
  have := φ0.ne'
  have := φ1.ne'
  have G0 := (P.gam_pos n).ne'
  have := (P.gam_pos (n + 1)).ne'
  have eg : g (n + 1) = phi α iot g n * gam α iot g n := by
    unfold phi; field_simp
  unfold vth
  rw [eg]
  field_simp

/-- (G1) `↔` (G2). -/
theorem G1_iff_G2 (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    q * α ^ 2 * th α iot N g (n + 1) * phi α iot g n * g (n + 1) ≤ g (n + 2) ↔
      rho α q iot N g n ≤ 1 := by
  obtain ⟨φ1, _⟩ := P.bayes (n + 1)
  have G := P.gam_pos (n + 1)
  have eg2 : g (n + 2) = phi α iot g (n + 1) * gam α iot g (n + 1) := by
    unfold phi; have := G.ne'; field_simp
  have e : rho α q iot N g n =
      q * α ^ 2 * th α iot N g (n + 1) * phi α iot g n * g (n + 1) / g (n + 2) := by
    rw [eg2]
    unfold rho vth
    have := G.ne'
    have := φ1.ne'
    field_simp
  rw [e, div_le_one (P.g_pos _)]

/-- (G2) `↔` (G3). -/
theorem G2_iff_G3 (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    rho α q iot N g n ≤ 1 ↔
      z (n + 1) / phi α iot g (n + 1) ≤ z n / (phi α iot g n - yy α iot g n / N) := by
  have s0 := P.signs n
  have s1 := P.signs (n + 1)
  obtain ⟨φ0, _⟩ := P.bayes n
  have e1 : 0 < 1 - et α iot N g n := by linarith [s0.1, s0.2.2.1]
  have hN : (N:ℝ) ≠ 0 := (show (0:ℝ) < N by linarith [P.N_real]).ne'
  have den : phi α iot g n - yy α iot g n / N = phi α iot g n * (1 - et α iot N g n) := by
    unfold et; have := φ0.ne'; field_simp
  have τ0 := P.τ_pos
  have G3 : z (n + 1) / phi α iot g (n + 1) ≤ z n / (phi α iot g n - yy α iot g n / N) ↔
      rr α iot τ g z (n + 1) * (1 - et α iot N g n) ≤ rr α iot τ g z n := by
    have a : z (n + 1) / phi α iot g (n + 1) = rr α iot τ g z (n + 1) / (2 * τ) := by
      unfold rr; have := τ0.ne'; field_simp
    have b : z n / (phi α iot g n - yy α iot g n / N) =
        rr α iot τ g z n / (1 - et α iot N g n) / (2 * τ) := by
      rw [den]; unfold rr; have := τ0.ne'; have := φ0.ne'; have := e1.ne'; field_simp
    rw [a, b, div_le_div_iff_of_pos_right (mul_pos two_pos τ0), le_div_iff₀ e1]
  have h := P.recursion n
  rw [(P.lemma_a n).2.1] at h
  have id : rr α iot τ g z (n + 1) * (1 - et α iot N g n) - rr α iot τ g z n =
      rr α iot τ g z n * (1 - rr α iot τ g z (n + 1)) * (rho α q iot N g n - 1) := by
    linear_combination h
  have pos : 0 < rr α iot τ g z n * (1 - rr α iot τ g z (n + 1)) :=
    mul_pos s0.1 (by linarith [s1.2.2.2.1])
  rw [G3, ← sub_nonpos (b := rr α iot τ g z n), id, ← sub_nonpos (a := rho α q iot N g n)]
  constructor
  · intro hh
    exact mul_nonpos_of_nonneg_of_nonpos pos.le hh
  · intro hh
    by_contra hc
    exact absurd hh (not_le.mpr (mul_pos pos (not_le.mp hc)))

/-- The threshold side of `igr:thm:gap`: `ρ_t ≤ 1` iff `y_{t+1} ≤ y_S(y_t)` iff (G4).
The second part records the failing case. -/
theorem G4 (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    (rho α q iot N g n ≤ 1 ↔
        α ^ 2 * q * (q * vth α iot g n) ^ 2 ≤ Lc N (q * vth α iot g n) (yy α iot g n)) ∧
      (rho α q iot N g n ≤ 1 ↔
        yy α iot g (n + 1) ≤ yS N (q * vth α iot g n) (yy α iot g n)) := by
  obtain ⟨φ0, y0, _⟩ := P.bayes n
  obtain ⟨φ1, y1, _⟩ := P.bayes (n + 1)
  have s0 := P.signs n
  have s1 := P.signs (n + 1)
  have hN1 := P.N_real
  have hN0 : (0:ℝ) < N := by linarith
  set c := q * vth α iot g n with hc
  set y := yy α iot g n with hy
  set y' := yy α iot g (n + 1) with hy'
  have ephi : phi α iot g n = 1 - y := by rw [hy]; unfold yy; ring
  have ephi' : phi α iot g (n + 1) = 1 - y' := by rw [hy']; unfold yy; ring
  have u0 : 0 < 1 - y := ephi ▸ φ0
  have u1 : 0 < 1 - y' := ephi' ▸ φ1
  have v0 : 0 < vth α iot g n :=
    div_pos (mul_pos (pow_pos P.α_pos _) (P.g_pos _)) (P.gam_pos _)
  have v1 : vth α iot g n ≤ 1 := by
    unfold vth
    rw [div_le_one (P.gam_pos _)]
    unfold gam
    linarith [P.iot_nonneg]
  have c0 : 0 < c := mul_pos P.q_pos v0
  have c1 : c < 1 := by
    have := mul_le_mul_of_nonneg_left v1 P.q_pos.le
    linarith [P.q_lt]
  have cu : c * (1 - y) < 1 := by
    have := mul_le_mul_of_nonneg_right c1.le u0.le
    linarith
  set D := (N:ℝ) - (N - 1) * c * (1 - y) with hD
  have D0 : 0 < D := by
    have := mul_le_mul_of_nonneg_left cu.le (show 0 ≤ (N:ℝ) - 1 by linarith)
    have e : D = N - (N - 1) * (c * (1 - y)) := by rw [hD]; ring
    linarith
  set Y := yS N c y with hY
  have eY : Y = N * (1 - c * (1 - y)) / D := rfl
  have Y0 : 0 < Y := by rw [eY]; exact div_pos (mul_pos hN0 (by linarith)) D0
  have eu : 1 - Y = c * (1 - y) / D := by
    rw [eY, eq_div_iff D0.ne', sub_mul, div_mul_cancel₀ _ D0.ne', hD]; ring
  have uY : 0 < 1 - Y := by rw [eu]; exact div_pos (mul_pos c0 u0) D0
  -- `ρ` as a function of the next trade share
  set th1 : ℝ → ℝ := fun t => 1 - t * ((N - 1) / N) with hth
  set R : ℝ → ℝ := fun t => c * (1 - y) * th1 t / (1 - t) with hR
  have thpos : ∀ t : ℝ, t < 1 → 0 < th1 t := by
    intro t ht
    have e : th1 t = ((1 - t) * (N - 1) + 1) / N := by
      simp only [hth]; field_simp; ring
    rw [e]
    exact div_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (by linarith)) one_pos) hN0
  have Rmono : ∀ a b : ℝ, a < 1 → b < 1 → a < b → R a < R b := by
    intro a b ha hb hab
    have e : ∀ t : ℝ, t < 1 → R t = c * (1 - y) * ((N - 1) / N + 1 / N / (1 - t)) := by
      intro t ht
      have : (1:ℝ) - t ≠ 0 := (sub_pos.mpr ht).ne'
      have := hN0.ne'
      simp only [hR, hth]; field_simp; ring
    rw [e a ha, e b hb]
    refine mul_lt_mul_of_pos_left ?_ (mul_pos c0 u0)
    have : 1 / (N:ℝ) / (1 - a) < 1 / N / (1 - b) :=
      div_lt_div_of_pos_left (one_div_pos.mpr hN0) (sub_pos.mpr hb) (by linarith)
    linarith
  have eR : rho α q iot N g n = R y' := by
    unfold rho th
    simp only [hR, hth]
    rw [hc, ephi, ephi', ← hy']
    ring
  have RY : R Y = 1 := by
    have e : th1 Y = (1 - Y) / (c * (1 - y)) := by
      have h1 : th1 Y = ((1 - Y) * (N - 1) + 1) / N := by
        simp only [hth]; field_simp; ring
      rw [h1, eu]
      have := D0.ne'
      have := u0.ne'
      have := c0.ne'
      have := hN0.ne'
      field_simp
      rw [hD]; ring
    simp only [hR]
    rw [e]
    have := uY.ne'
    have := u0.ne'
    have := c0.ne'
    field_simp
  have y'1 : y' < 1 := by linarith
  have Y1 : Y < 1 := by linarith
  have part2 : rho α q iot N g n ≤ 1 ↔ y' ≤ Y := by
    rw [eR, ← RY]
    constructor
    · intro h
      by_contra hcon
      exact absurd (Rmono Y y' Y1 y'1 (not_le.mp hcon)) (not_lt.mpr h)
    · intro h
      rcases h.lt_or_eq with h | h
      · exact (Rmono y' Y y'1 Y1 h).le
      · rw [h]
  refine ⟨?_, part2⟩
  -- the two increasing functions
  set f1 : ℝ → ℝ := fun t => t / (1 - t) ^ 3 with hf1
  set K := vth α iot g n * (1 - y) ^ 2 / (y * α ^ 2) with hK
  have K0 : 0 < K := div_pos (mul_pos v0 (pow_pos u0 _)) (mul_pos y0 (pow_pos P.α_pos _))
  have f1mono : ∀ a b : ℝ, 0 < a → b < 1 → a ≤ b → f1 a ≤ f1 b := by
    intro a b ha hb hab
    exact div_le_div₀ (by linarith) hab (pow_pos (by linarith) _)
      (pow_le_pow_left₀ (by linarith) (by linarith) 3)
  have f1strict : ∀ a b : ℝ, 0 < a → b < 1 → a < b → f1 a < f1 b := by
    intro a b ha hb hab
    exact div_lt_div₀ hab (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by linarith)
      (pow_pos (by linarith) _)
  have fR : ∀ t : ℝ, t < 1 → 0 < t → f1 t / R t ^ 2 =
      t / ((1 - t) * th1 t ^ 2) / (c * (1 - y)) ^ 2 := by
    intro t ht t0
    have := (sub_pos.mpr ht).ne'
    have := (thpos t ht).ne'
    have := u0.ne'
    have := c0.ne'
    simp only [hf1, hR]
    field_simp
  have f2mono : ∀ a b : ℝ, 0 < a → b < 1 → a ≤ b → f1 a / R a ^ 2 ≤ f1 b / R b ^ 2 := by
    intro a b ha hb hab
    rw [fR a (by linarith) ha, fR b hb (by linarith)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have th_le : th1 b ≤ th1 a := by
      simp only [hth]
      have := mul_le_mul_of_nonneg_right hab
        (div_nonneg (show 0 ≤ (N:ℝ) - 1 by linarith) hN0.le)
      linarith
    exact div_le_div₀ (by linarith) hab
      (mul_pos (by linarith) (pow_pos (thpos b hb) _))
      (mul_le_mul (by linarith) (pow_le_pow_left₀ (thpos b hb).le th_le 2) (sq_nonneg _)
        (by linarith))
  have f2strict : ∀ a b : ℝ, 0 < a → b < 1 → a < b → f1 a / R a ^ 2 < f1 b / R b ^ 2 := by
    intro a b ha hb hab
    rw [fR a (by linarith) ha, fR b hb (by linarith)]
    refine div_lt_div_of_pos_right ?_ (pow_pos (mul_pos c0 u0) _)
    have th_le : th1 b ≤ th1 a := by
      simp only [hth]
      have := mul_le_mul_of_nonneg_right hab.le
        (div_nonneg (show 0 ≤ (N:ℝ) - 1 by linarith) hN0.le)
      linarith
    exact div_lt_div₀ hab
      (mul_le_mul (by linarith) (pow_le_pow_left₀ (thpos b hb).le th_le 2) (sq_nonneg _)
        (by linarith)) (by linarith) (mul_pos (by linarith) (pow_pos (thpos b hb) _))
  set r := rr α iot τ g z n with hr
  set r' := rr α iot τ g z (n + 1) with hr'
  set s := r' / r with hs
  have s_pos : 0 < s := div_pos s1.1 s0.1
  have s_sq : s ^ 2 = K * f1 y' := by
    rw [hs, hr, hr', P.rr_ratio n, ephi, ephi', ← hy, ← hy', hK, hf1]
    have := P.α_pos.ne'
    have := y0.ne'
    have := u1.ne'
    field_simp
  set w := sqrt (K * f1 Y) with hw
  have f1Y : 0 < f1 Y := div_pos Y0 (pow_pos uY _)
  have w0 : 0 < w := sqrt_pos.mpr (mul_pos K0 f1Y)
  have w_sq : w ^ 2 = K * f1 Y := sq_sqrt (mul_pos K0 f1Y).le
  set ρ := rho α q iot N g n with hρ
  have ρ0 : 0 < ρ := (P.rho_pos n).1
  have ψ0 : 0 < ps α q lam A n := (P.rho_pos n).2
  have eψ : ps α q lam A n = 1 - et α iot N g n - r := (P.lemma_a n).2.1
  -- `Λ(y_{t+1}) = 1`
  have Λ : ps α q lam A n * (s / ρ) + r * s = 1 := by
    have h := P.recursion n
    rw [← hr, ← hr', ← hρ] at h
    have := s0.1.ne'
    have := ρ0.ne'
    rw [hs]
    field_simp
    linear_combination h
  have sρ_sq : (s / ρ) ^ 2 = K * (f1 y' / R y' ^ 2) := by
    rw [div_pow, s_sq, eR]; ring
  have w_sq' : w ^ 2 = K * (f1 Y / R Y ^ 2) := by
    rw [w_sq, RY]; ring
  have sρ0 : 0 < s / ρ := div_pos s_pos ρ0
  have e1 : 0 < 1 - et α iot N g n := by linarith [s0.1, s0.2.2.1]
  have eL : Lc N c y / (α ^ 2 * q * c ^ 2) = ((1 - et α iot N g n) * w) ^ 2 := by
    have ev : vth α iot g n = c / q := by
      have := P.q_pos.ne'
      rw [hc]; field_simp
    have ee : et α iot N g n = y / (N * (1 - y)) := by unfold et; rw [ephi]
    have eD : (N:ℝ) - c * (N - 1) * (1 - y) = D := by rw [hD]; ring
    have := P.α_pos.ne'
    have := P.q_pos.ne'
    have := y0.ne'
    have := u0.ne'
    have := c0.ne'
    have := D0.ne'
    rw [mul_pow (1 - et α iot N g n), w_sq, hK, hf1, ev, ee]
    simp only
    rw [eu, eY]
    unfold Lc
    rw [eD]
    field_simp
  have den : 0 < α ^ 2 * q * c ^ 2 :=
    mul_pos (mul_pos (pow_pos P.α_pos _) P.q_pos) (pow_pos c0 _)
  have G4iff : α ^ 2 * q * c ^ 2 ≤ Lc N c y ↔ 1 ≤ (1 - et α iot N g n) * w := by
    rw [← one_le_div den, eL, one_le_sq_iff₀ (mul_nonneg e1.le w0.le)]
  have esum : (1 - et α iot N g n) * w = ps α q lam A n * w + r * w := by
    rw [eψ]; ring
  rw [G4iff, part2]
  constructor
  · intro h
    have a : s ≤ w := by
      refine (pow_le_pow_iff_left₀ s_pos.le w0.le two_ne_zero).mp ?_
      rw [s_sq, w_sq]
      exact mul_le_mul_of_nonneg_left (f1mono y' Y y1 Y1 h) K0.le
    have b : s / ρ ≤ w := by
      refine (pow_le_pow_iff_left₀ sρ0.le w0.le two_ne_zero).mp ?_
      rw [sρ_sq, w_sq']
      exact mul_le_mul_of_nonneg_left (f2mono y' Y y1 Y1 h) K0.le
    have m1 := mul_le_mul_of_nonneg_left b ψ0.le
    have m2 := mul_le_mul_of_nonneg_left a s0.1.le
    linarith
  · intro h
    by_contra hcon
    have hlt : Y < y' := not_le.mp hcon
    have a : w < s := by
      refine (pow_lt_pow_iff_left₀ w0.le s_pos.le two_ne_zero).mp ?_
      rw [s_sq, w_sq]
      exact mul_lt_mul_of_pos_left (f1strict Y y' Y0 y'1 hlt) K0
    have b : w < s / ρ := by
      refine (pow_lt_pow_iff_left₀ w0.le sρ0.le two_ne_zero).mp ?_
      rw [sρ_sq, w_sq']
      exact mul_lt_mul_of_pos_left (f2strict Y y' Y0 y'1 hlt) K0
    have m1 := mul_lt_mul_of_pos_left b ψ0
    have m2 := mul_lt_mul_of_pos_left a s0.1
    linarith

/-- The trade-share sufficient condition of `igr:thm:gap`. -/
theorem rho_le_one_of_share (P : Path α q S iot τ N g z lam A) (n : ℕ)
    (h : q * (1 - yy α iot g n) ≤ 1 - yy α iot g (n + 1)) : rho α q iot N g n ≤ 1 := by
  obtain ⟨φ0, _⟩ := P.bayes n
  obtain ⟨φ1, y1, _⟩ := P.bayes (n + 1)
  have ephi : ∀ k, 1 - yy α iot g k = phi α iot g k := fun k => by unfold yy; ring
  rw [ephi, ephi] at h
  have v0 : 0 ≤ vth α iot g n :=
    (div_pos (mul_pos (pow_pos P.α_pos _) (P.g_pos _)) (P.gam_pos _)).le
  have v1 : vth α iot g n ≤ 1 := by
    unfold vth
    rw [div_le_one (P.gam_pos _)]
    unfold gam
    linarith [P.iot_nonneg]
  have t0 := (P.th_pos (n + 1)).le
  have t1 : th α iot N g (n + 1) ≤ 1 := by
    have hN := P.N_real
    have : 0 ≤ yy α iot g (n + 1) * (((N:ℝ) - 1) / N) :=
      mul_nonneg y1.le (div_nonneg (by linarith) (by linarith))
    unfold th; linarith
  have v : vth α iot g n * th α iot N g (n + 1) ≤ 1 := (mul_le_of_le_one_left t0 v1).trans t1
  unfold rho
  rw [div_le_one φ1]
  have m := mul_le_mul_of_nonneg_left v (mul_nonneg P.q_pos.le φ0.le)
  have e : q * vth α iot g n * th α iot N g (n + 1) * phi α iot g n =
      q * phi α iot g n * (vth α iot g n * th α iot N g (n + 1)) := by ring
  linarith

/-- **`igr:thm:gap`, conclusion**: if (G2) holds at every batch, no round trip pays. -/
theorem no_round_trip_of_gap (P : Path α q S iot τ N g z lam A)
    (h : ∀ n, rho α q iot N g n ≤ 1) (x : ℕ → ℝ)
    (hs : Summable (term α q (th α iot N g) lam x)) :
    Qform α q (th α iot N g) lam x ≤ 0 ∧ (x ≠ 0 → Qform α q (th α iot N g) lam x < 0) := by
  have hN0 : (0:ℝ) < N := by linarith [P.N_real]
  set w : ℕ → ℝ := fun n => th α iot N g n * phi α iot g n / 2 with hw
  have w0 : ∀ n, 0 < w n := fun n =>
    div_pos (mul_pos (P.th_pos n) (P.bayes n).1) two_pos
  have eu : ∀ n, q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1) =
      ps α q lam A n / (2 * (1 - rr α iot τ g z (n + 1))) := by
    intro n
    have s1 := P.signs (n + 1)
    have l1 := s1.2.2.2.2.2.ne'
    have φ1 := (P.bayes (n + 1)).1.ne'
    have r1 : 1 - rr α iot τ g z (n + 1) ≠ 0 := (show 0 < 1 - rr α iot τ g z (n + 1) by
      linarith [s1.2.2.2.1]).ne'
    have a1 := (P.lemma_a (n + 1)).2.2
    have er : phi α iot g (n + 1) - 2 * τ * z (n + 1) =
        phi α iot g (n + 1) * (1 - rr α iot τ g z (n + 1)) := by
      unfold rr; field_simp
    have eA : A (n + 1) = th α iot N g (n + 1) *
        (phi α iot g (n + 1) * (1 - rr α iot τ g z (n + 1))) / (2 * lam (n + 1)) := by
      rw [← er, ← a1]; field_simp
    unfold ps
    rw [eA]
    simp only [hw]
    field_simp
  have G3 : ∀ n, ps α q lam A n ≤
      (1 - et α iot N g n) * (1 - rr α iot τ g z (n + 1)) := by
    intro n
    have s0 := P.signs n
    have s1 := P.signs (n + 1)
    have hr := P.recursion n
    rw [(P.lemma_a n).2.1] at hr
    have pos : 0 ≤ rr α iot τ g z n * (1 - rr α iot τ g z (n + 1)) :=
      mul_nonneg s0.1.le (by linarith [s1.2.2.2.1])
    have := mul_le_mul_of_nonneg_left (h n) pos
    rw [(P.lemma_a n).2.1]
    nlinarith
  have half : ∀ n, q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1) ≤
      (1 - et α iot N g n) / 2 := by
    intro n
    have s1 := P.signs (n + 1)
    have r1 : 0 < 1 - rr α iot τ g z (n + 1) := by linarith [s1.2.2.2.1]
    rw [eu n, div_le_div_iff₀ (mul_pos two_pos r1) two_pos]
    have := G3 n
    linarith
  have lt1 : ∀ n, q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1) < 1 := by
    intro n
    have := (P.signs n).2.1
    linarith [half n]
  refine Qform_neg_of_certificate P.q_pos P.q_lt (fun n => (P.signs n).2.2.2.2.2) w w0 lt1
    (fun n => ?_) x hs
  have d0 : 0 < 1 - q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1) := sub_pos.mpr (lt1 n)
  rw [div_le_iff₀ (mul_pos four_pos d0)]
  have φ0 := (P.bayes n).1
  have eθ : th α iot N g n = phi α iot g n * (1 + et α iot N g n) := by
    rw [(P.lemma_a n).1]; unfold et; have := φ0.ne'; field_simp
  have t0 := P.th_pos n
  have key : th α iot N g n ≤
      2 * phi α iot g n * (1 - q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1)) := by
    have := mul_le_mul_of_nonneg_left (half n) φ0.le
    rw [eθ]
    nlinarith
  have := mul_le_mul_of_nonneg_left key t0.le
  have e : w n * (4 * (1 - q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1))) =
      th α iot N g n *
        (2 * phi α iot g n * (1 - q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1))) := by
    simp only [hw]; ring
  rw [e, sq]
  exact this

/-! ## Part 5: the lot corner -/

/-- **Forward invariance**: in the lot corner a failure of the gap certificate persists to the
next batch, and the trade share rises strictly. -/
theorem failure_persists (P : Path α q S 0 τ N g z lam A) (n : ℕ)
    (h : 1 < rho α q 0 N g n) :
    1 < rho α q 0 N g (n + 1) ∧ yy α 0 g n < yy α 0 g (n + 1) := by
  have hN1 := P.N_real
  have hN0 : (0:ℝ) < N := by linarith
  have v1 : ∀ k, vth α 0 g k = 1 := by
    intro k
    unfold vth gam
    rw [add_zero, div_self]
    exact (mul_pos (pow_pos P.α_pos _) (P.g_pos _)).ne'
  have c : ∀ k, q * vth α 0 g k = q := fun k => by rw [v1, mul_one]
  have F := P.G4 n
  rw [c] at F
  have fail4 : Lc N q (yy α 0 g n) < α ^ 2 * q * q ^ 2 :=
    lt_of_not_ge fun hh => absurd (F.1.mpr hh) (not_le.mpr h)
  have fail2 : yS N q (yy α 0 g n) < yy α 0 g (n + 1) :=
    lt_of_not_ge fun hh => absurd (F.2.mpr hh) (not_le.mpr h)
  have y0 := (P.bayes n).2.1
  have y1 := (P.signs (n + 1)).2.2.2.2.1
  have yb := (P.signs n).2.2.2.2.1
  have u0 : 0 < 1 - yy α 0 g n := by
    have := (P.bayes n).1
    unfold yy; linarith
  have rise : yy α 0 g n < yS N q (yy α 0 g n) := by
    set y := yy α 0 g n with hy
    have D0 : 0 < (N:ℝ) - (N - 1) * q * (1 - y) := by
      have qu : q * (1 - y) ≤ 1 := by nlinarith [P.q_pos, P.q_lt]
      have := mul_le_mul_of_nonneg_left qu (show 0 ≤ (N:ℝ) - 1 by linarith)
      nlinarith
    unfold yS
    rw [lt_div_iff₀ D0]
    have key : q * ((1 - y) * (N - 1) + 1) < N := by
      have h1 : (1 - y) * (N - 1) + 1 ≤ N := by
        have := mul_le_mul_of_nonneg_right (show 1 - y ≤ 1 by linarith)
          (show 0 ≤ (N:ℝ) - 1 by linarith)
        linarith
      have h2 : 0 < (1 - y) * (N - 1) + 1 :=
        add_pos_of_nonneg_of_pos (mul_nonneg u0.le (by linarith)) one_pos
      have := mul_lt_mul_of_pos_right P.q_lt h2
      linarith
    have := mul_lt_mul_of_pos_left key u0
    nlinarith
  have inc : yy α 0 g n < yy α 0 g (n + 1) := rise.trans fail2
  refine ⟨?_, inc⟩
  have small : α ^ 2 * q * q ^ 2 ≤ q ^ 2 := by
    have a : α ^ 2 ≤ 1 := pow_le_one₀ P.α_pos.le P.α_le
    have b : α ^ 2 * q ≤ 1 := (mul_le_of_le_one_left P.q_pos.le a).trans P.q_lt.le
    exact mul_le_of_le_one_left (sq_nonneg _) b
  have dec := Lc_strictly_decreasing hN1 P.q_pos P.q_lt.le y0 inc y1
    (lt_of_lt_of_le fail4 small)
  have F' := P.G4 (n + 1)
  rw [c] at F'
  exact lt_of_not_ge fun hh => absurd (F'.1.mp hh) (not_le.mpr (dec.trans fail4))

/-- **`igr:thm:lot`**: every solution in the lot corner `ι = 0` satisfies (G2) at every batch. -/
theorem lot_rho_le_one (P : Path α q S 0 τ N g z lam A) (n : ℕ) : rho α q 0 N g n ≤ 1 := by
  by_contra hcon
  have hN1 := P.N_real
  have all : ∀ k, 1 < rho α q 0 N g (n + k) := by
    intro k
    induction k with
    | zero => exact not_le.mp hcon
    | succ k ih => exact (P.failure_persists (n + k) ih).1
  set u : ℕ → ℝ := fun k => yy α 0 g (n + k) with hu
  have mono : Monotone u := monotone_nat_of_le_succ fun k =>
    (P.failure_persists (n + k) (all k)).2.le
  have bdd : BddAbove (range u) := ⟨N / (N + 1), by
    rintro _ ⟨k, rfl⟩; exact (P.signs _).2.2.2.2.1.le⟩
  have lim : Tendsto u atTop (𝓝 (⨆ k, u k)) := tendsto_atTop_ciSup mono bdd
  set Y := ⨆ k, u k with hY
  have Yle : Y ≤ N / (N + 1) := ciSup_le fun k => (P.signs _).2.2.2.2.1.le
  have Y0 : 0 < Y := lt_of_lt_of_le (P.bayes (n + 0)).2.1 (le_ciSup bdd 0)
  have Y1 : Y < 1 := lt_of_le_of_lt Yle (by rw [div_lt_one (by linarith)]; linarith)
  have D0 : 0 < (N:ℝ) - (N - 1) * q * (1 - Y) := by
    have qu : q * (1 - Y) ≤ q * 1 := mul_le_mul_of_nonneg_left (by linarith) P.q_pos.le
    have := mul_le_mul_of_nonneg_left qu (show 0 ≤ (N:ℝ) - 1 by linarith)
    nlinarith [P.q_lt, P.q_pos]
  have step : ∀ k, yS N q (u k) ≤ u (k + 1) := by
    intro k
    have v1 : vth α 0 g (n + k) = 1 := by
      unfold vth gam
      rw [add_zero, div_self]
      exact (mul_pos (pow_pos P.α_pos _) (P.g_pos _)).ne'
    have F := (P.G4 (n + k)).2
    rw [v1, mul_one] at F
    exact (lt_of_not_ge fun hh => absurd (F.mpr hh) (not_le.mpr (all k))).le
  have cont : ContinuousAt (yS N q) Y := by
    unfold yS
    exact (by fun_prop : ContinuousAt (fun y : ℝ => (N:ℝ) * (1 - q * (1 - y))) Y).div
      (by fun_prop) D0.ne'
  have fix : yS N q Y ≤ Y :=
    le_of_tendsto_of_tendsto' (cont.tendsto.comp lim) (lim.comp (tendsto_add_atTop_nat 1)) step
  have rise : Y < yS N q Y := by
    have v0 : 0 < 1 - Y := by linarith
    unfold yS
    rw [lt_div_iff₀ D0]
    have key : q * ((1 - Y) * (N - 1) + 1) < N := by
      have h1 : (1 - Y) * (N - 1) + 1 ≤ N := by
        have := mul_le_mul_of_nonneg_right (show 1 - Y ≤ 1 by linarith)
          (show 0 ≤ (N:ℝ) - 1 by linarith)
        linarith
      have h2 : 0 < (1 - Y) * (N - 1) + 1 :=
        add_pos_of_nonneg_of_pos (mul_nonneg v0.le (by linarith)) one_pos
      have := mul_lt_mul_of_pos_right P.q_lt h2
      linarith
    have := mul_lt_mul_of_pos_left key v0
    nlinarith
  linarith

/-- **`igr:thm:lot`, conclusions**: the gap certificate (G1) holds at every batch, and no round
trip pays. -/
theorem lot_corner (P : Path α q S 0 τ N g z lam A) :
    (∀ n, q * α ^ 2 * th α 0 N g (n + 1) * phi α 0 g n * g (n + 1) ≤ g (n + 2)) ∧
      ∀ x : ℕ → ℝ, Summable (term α q (th α 0 N g) lam x) →
        Qform α q (th α 0 N g) lam x ≤ 0 ∧
          (x ≠ 0 → Qform α q (th α 0 N g) lam x < 0) :=
  ⟨fun n => (P.G1_iff_G2 n).mpr (P.lot_rho_le_one n),
    fun x hs => P.no_round_trip_of_gap P.lot_rho_le_one x hs⟩

end Path

end FamaV400.JacobiLot
