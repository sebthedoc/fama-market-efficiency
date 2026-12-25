/-
TransitionPathCore: solutions of the transition system `jbs:eq:path` exist, so the theorems
about the structure `Path` are not vacuous.

* Part 1: an explicit stationary solution with rational entries for every number `N ≥ 1`
  of insiders.
* Part 2: a solution with `A` bounded exists for all primitives
  `α ∈ (0,1]`, `q ∈ (0,1)`, `S > 0`, `ι ≥ 0`, `τ > 0`, `N ≥ 1`, `g₀ > 0`, the lot corner
  `ι = 0` included. The proof shoots on the first order size in the finite-horizon system
  (intermediate value theorem) and passes to the limit by compactness.

Indexing as in `JacobiLotCornerCore`: batch `t ≥ 1` of the text is index `n = t - 1`.
Imports `JacobiLotCornerCore` and `JacobiNTwoCore` (Mathlib through them).
-/
import JacobiLotCornerCore
import JacobiNTwoCore

open Real Set Filter Topology

namespace FamaV400.JacobiLot

/-! ## Part 1: a stationary solution for every `N ≥ 1` -/

namespace Stationary

/-- `θ = (4N+1)/(5N)`. -/
noncomputable def θs (N : ℕ) : ℝ := (4 * N + 1) / (5 * N)

/-- `r = (θ (1 - c₁ φ²) - 2y/N) / (θ (1 - c₁ φ²) - y/N)` with `y = 1/5`, `c₁ = 1/8`. -/
noncomputable def rs (N : ℕ) : ℝ := (θs N * (23 / 25) - 2 / (5 * N)) / (θs N * (23 / 25) - 1 / (5 * N))

noncomputable def τs (N : ℕ) : ℝ := rs N * (2 / 5)

noncomputable def lams (N : ℕ) : ℝ := 1 / (5 * N)

noncomputable def As (N : ℕ) : ℝ := θs N * (4 / 5) * (1 - rs N) / (2 * lams N)

/-- The stationary solution: `α = q = 1/2`, `S = 4N²`, `ι = g = 4/5`, `z = 1`. -/
theorem path (N : ℕ) (hN : 1 ≤ N) :
    Path (1 / 2) (1 / 2) (4 * N ^ 2) (4 / 5) (τs N) N
      (fun _ => 4 / 5) (fun _ => 1) (fun _ => lams N) (fun _ => As N) := by
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : (0:ℝ) < N := by linarith
  have hn := n0.ne'
  have d1 : 0 < θs N * (23 / 25) - 1 / (5 * N) := by
    have e : θs N * (23 / 25) - 1 / (5 * N) = (92 * N - 2) / (125 * N) := by
      unfold θs; field_simp; ring
    rw [e]; exact div_pos (by linarith) (by linarith)
  have d2 : 0 < θs N * (23 / 25) - 2 / (5 * N) := by
    have e : θs N * (23 / 25) - 2 / (5 * N) = (92 * N - 27) / (125 * N) := by
      unfold θs; field_simp; ring
    rw [e]; exact div_pos (by linarith) (by linarith)
  have r0 : 0 < rs N := div_pos d2 d1
  have r1 : rs N < 1 := by
    unfold rs
    rw [div_lt_one d1]
    have : 1 / (5 * (N:ℝ)) < 2 / (5 * N) :=
      div_lt_div_of_pos_right one_lt_two (by linarith)
    linarith
  have gamma : (1 / 2 : ℝ) ^ 2 * (4 / 5) + 4 / 5 = 1 := by norm_num
  have e92 : (92:ℝ) * N - 2 ≠ 0 := (show (0:ℝ) < 92 * N - 2 by linarith).ne'
  have ers : rs N = (92 * N - 27) / (92 * N - 2) := by
    unfold rs θs
    rw [div_eq_div_iff (by unfold θs at d1; exact d1.ne') e92]
    field_simp
    ring
  refine
    { α_pos := by norm_num
      α_le := by norm_num
      q_pos := by norm_num
      q_lt := by norm_num
      S_pos := mul_pos four_pos (pow_pos n0 2)
      iot_nonneg := by norm_num
      τ_pos := mul_pos r0 (by norm_num)
      N_pos := hN
      g0_pos := by norm_num
      z_pos := fun _ => one_pos
      A_nonneg := fun _ => ?_
      price := fun _ => ?_
      gap := fun _ => ?_
      value := fun _ => ?_
      foc := fun _ => ?_ }
  · have : 0 < θs N := div_pos (by linarith) (by linarith)
    have : 0 < lams N := div_pos one_pos (by linarith)
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) (by linarith))
      (by positivity)
  · unfold lams
    rw [gamma]
    field_simp
    ring
  · rw [gamma]
    field_simp
    ring
  · have eθ : 1 - lams N * (N * 1) * ((N - 1) / N) = θs N := by
      unfold lams θs; field_simp; ring
    have hr : rs N * (θs N * (23 / 25) - 1 / (5 * N)) = θs N * (23 / 25) - 2 / (5 * N) :=
      div_mul_cancel₀ _ d1.ne'
    have eθ' : θs N = 4 / 5 + 1 / (5 * N) := by unfold θs; field_simp
    have key : 2 * θs N * (1 - rs N) * (23 / 25) = (1 / N) * (4 / 5 - 2 * rs N / 5) := by
      have e2 : (1:ℝ) / (5 * N) = (1 / N) / 5 := by ring
      have e3 : (2:ℝ) / (5 * N) = 2 * (1 / N) / 5 := by ring
      rw [e2, e3] at hr
      rw [e2] at eθ'
      linear_combination (-2) * hr
    have eA : As N = 2 * θs N * (1 - rs N) / (1 / N) := by
      unfold As lams; field_simp; ring
    have val : As N * (23 / 25) = θs N - lams N - τs N := by
      have a : As N * (23 / 25) = (2 * θs N * (1 - rs N) * (23 / 25)) / (1 / N) := by
        rw [eA]; ring
      rw [a, key, mul_div_cancel_left₀ _ (one_div_ne_zero hn), eθ']
      unfold lams τs; ring
    rw [gamma, eθ]
    linear_combination val
  · have eθ : 1 - lams N * (N * 1) * ((N - 1) / N) = θs N := by
      unfold lams θs; field_simp; ring
    have hr : rs N * (θs N * (23 / 25) - 1 / (5 * N)) = θs N * (23 / 25) - 2 / (5 * N) :=
      div_mul_cancel₀ _ d1.ne'
    have eθ' : θs N = 4 / 5 + 1 / (5 * N) := by unfold θs; field_simp
    have lA : lams N * As N = 2 / 5 * θs N * (1 - rs N) := by
      unfold As lams; field_simp; ring
    have l2 : lams N ^ 2 * As N = lams N * (2 / 5 * θs N * (1 - rs N)) := by
      rw [sq, mul_assoc, lA]
    have a : 2 * (lams N + τs N - 1 / 2 * (1 / 2) ^ 2 * lams N ^ 2 * As N) * 1 =
        2 * (lams N + τs N - 1 / 8 * (lams N ^ 2 * As N)) := by ring
    have b : θs N * (1 - 2 * (1 / 2 * (1 / 2) ^ 2) * lams N * As N) =
        θs N * (1 - 1 / 4 * (lams N * As N)) := by ring
    rw [eθ, a, b, l2, lA]
    have e1 : lams N = (1 / N) / 5 := by unfold lams; ring
    have e2 : (1:ℝ) / (5 * N) = (1 / N) / 5 := by ring
    have e3 : (2:ℝ) / (5 * N) = 2 * (1 / N) / 5 := by ring
    rw [e2, e3] at hr
    rw [e2] at eθ'
    rw [e1]
    unfold τs
    generalize (1:ℝ) / N = m at hr eθ' ⊢
    rw [eθ'] at hr ⊢
    linear_combination (1:ℝ) * hr

/-- The `N = 1` instance. -/
theorem path_one : Path (1 / 2) (1 / 2) 4 (4 / 5) (τs 1) 1
    (fun _ => 4 / 5) (fun _ => 1) (fun _ => lams 1) (fun _ => As 1) := by
  have h := path 1 le_rfl
  norm_num only [Nat.cast_one] at h
  exact h

/-- The `N = 2` instance. -/
theorem path_two : Path (1 / 2) (1 / 2) 16 (4 / 5) (τs 2) 2
    (fun _ => 4 / 5) (fun _ => 1) (fun _ => lams 2) (fun _ => As 2) := by
  have h := path 2 one_le_two
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Stationary

/-! ## Part 2: existence for all primitives -/

namespace Exist

/-- `γ = α² g + ι`. -/
def gm (α iot g : ℝ) : ℝ := α ^ 2 * g + iot

/-- `φ = S / ((N z)² γ + S)`. -/
noncomputable def fz (N S γ z : ℝ) : ℝ := S / ((N * z) ^ 2 * γ + S)

/-- `η = N z² γ / S`. -/
noncomputable def ez (N S γ z : ℝ) : ℝ := N * z ^ 2 * γ / S

/-- `r = 2 τ z / φ`. -/
noncomputable def rz (N S τ γ z : ℝ) : ℝ := 2 * τ * z * ((N * z) ^ 2 * γ + S) / S

/-- The equation for the next order size `z`, with `p = (γ, a, b)`: its root solves
`r' a / (1 + η') = b (1 - r')`. -/
noncomputable def Fz (N S τ : ℝ) (p : ℝ × ℝ × ℝ) (z : ℝ) : ℝ :=
  p.2.1 * (rz N S τ p.1 z / (1 + ez N S p.1 z)) + p.2.2 * (rz N S τ p.1 z - 1)

/-- Admissible parameters: `γ > 0`, `a ≥ 0`, `b > 0`. -/
def Adm : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 ≤ p.2.1 ∧ 0 < p.2.2}

section

variable {N S τ γ : ℝ}

theorem ez_nonneg (hN : 1 ≤ N) (hS : 0 < S) (hγ : 0 < γ) (z : ℝ) : 0 ≤ ez N S γ z :=
  div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hγ.le) hS.le

theorem rz_div (hN : 1 ≤ N) (hS : 0 < S) (hγ : 0 < γ) (z : ℝ) :
    rz N S τ γ z / (1 + ez N S γ z) =
      2 * τ * z * ((N * z) ^ 2 * γ + S) / (S + N * z ^ 2 * γ) := by
  have d : 0 < S + N * z ^ 2 * γ :=
    add_pos_of_pos_of_nonneg hS
      (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hγ.le)
  unfold rz ez
  have := d.ne'
  have := hS.ne'
  field_simp

theorem strictMono_rz_div (hN : 1 ≤ N) (hS : 0 < S) (hγ : 0 < γ) (hτ : 0 < τ) :
    StrictMonoOn (fun z => rz N S τ γ z / (1 + ez N S γ z)) (Ici 0) := by
  intro x hx y hy h
  have x0 : 0 ≤ x := hx
  have y0 : 0 ≤ y := hy
  have N0 : 0 ≤ N := by linarith
  have d : ∀ z : ℝ, 0 < S + N * z ^ 2 * γ := fun z =>
    add_pos_of_pos_of_nonneg hS (mul_nonneg (mul_nonneg N0 (sq_nonneg _)) hγ.le)
  simp only [rz_div hN hS hγ]
  rw [div_lt_div_iff₀ (d x) (d y)]
  have key : y * ((N * y) ^ 2 * γ + S) * (S + N * x ^ 2 * γ) -
      x * ((N * x) ^ 2 * γ + S) * (S + N * y ^ 2 * γ) =
      (y - x) * (S ^ 2 + N ^ 3 * γ ^ 2 * x ^ 2 * y ^ 2 +
        N * γ * S * (N * (x ^ 2 + x * y + y ^ 2) - x * y)) := by ring
  have pos : 0 < (y - x) * (S ^ 2 + N ^ 3 * γ ^ 2 * x ^ 2 * y ^ 2 +
      N * γ * S * (N * (x ^ 2 + x * y + y ^ 2) - x * y)) := by
    refine mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (pow_pos hS 2) ?_) ?_)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg N0 3) (sq_nonneg _))
        (sq_nonneg _)) (sq_nonneg _)
    · refine mul_nonneg (mul_nonneg (mul_nonneg N0 hγ.le) hS.le) ?_
      have a : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
        have := mul_nonneg x0 y0
        linarith [sq_nonneg x, sq_nonneg y]
      have b := le_mul_of_one_le_left a hN
      linarith [sq_nonneg x, sq_nonneg y]
  have m := mul_lt_mul_of_pos_left (show
      y * ((N * y) ^ 2 * γ + S) * (S + N * x ^ 2 * γ) >
      x * ((N * x) ^ 2 * γ + S) * (S + N * y ^ 2 * γ) by linarith)
    (mul_pos two_pos hτ)
  linear_combination m

theorem rz_zero : rz N S τ γ 0 = 0 := by simp [rz]

theorem two_tau_le_rz (hS : 0 < S) (hγ : 0 < γ) (hτ : 0 < τ) {z : ℝ} (hz : 0 ≤ z) :
    2 * τ * z ≤ rz N S τ γ z := by
  unfold rz
  rw [le_div_iff₀ hS]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg zero_le_two hτ.le) hz)
  have := mul_nonneg (sq_nonneg (N * z)) hγ.le
  linarith

theorem strictMono_Fz (hN : 1 ≤ N) (hS : 0 < S) (hτ : 0 < τ) {p : ℝ × ℝ × ℝ} (hp : p ∈ Adm) :
    StrictMonoOn (Fz N S τ p) (Ici 0) := by
  intro x hx y hy h
  have a := (strictMono_rz_div hN hS hp.1 hτ hx hy h).le
  have b : rz N S τ p.1 x < rz N S τ p.1 y := by
    have x0 : 0 ≤ x := hx
    have sq : (N * x) ^ 2 ≤ (N * y) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) x0)
        (mul_le_mul_of_nonneg_left h.le (by linarith)) 2
    unfold rz
    refine div_lt_div_of_pos_right ?_ hS
    have m1 : 2 * τ * x < 2 * τ * y := mul_lt_mul_of_pos_left h (mul_pos two_pos hτ)
    have m2 : (N * x) ^ 2 * p.1 + S ≤ (N * y) ^ 2 * p.1 + S := by
      linarith [mul_le_mul_of_nonneg_right sq hp.1.le]
    have m3 : 0 < (N * x) ^ 2 * p.1 + S :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hp.1.le) hS
    exact mul_lt_mul m1 m2 m3 (mul_nonneg (mul_nonneg zero_le_two hτ.le) (x0.trans h.le))
  unfold Fz
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a hp.2.1)
    (mul_lt_mul_of_pos_left (by linarith) hp.2.2)

theorem continuousOn_Fz (hN : 1 ≤ N) (hS : 0 < S) :
    ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ℝ => Fz N S τ w.1 w.2) {w | 0 < w.1.1} := by
  have h1 : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ => rz N S τ w.1.1 w.2 := by
    unfold rz; fun_prop
  have h2 : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ => 1 + ez N S w.1.1 w.2 := by
    unfold ez; fun_prop
  have h3 : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ => w.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have h4 : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ => w.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have d : ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ℝ =>
      rz N S τ w.1.1 w.2 / (1 + ez N S w.1.1 w.2)) {w | 0 < w.1.1} := by
    refine h1.continuousOn.div h2.continuousOn fun w hw => ?_
    have := ez_nonneg hN hS (show 0 < w.1.1 from hw) w.2
    linarith
  exact (h3.continuousOn.mul d).add (h4.continuousOn.mul (h1.continuousOn.sub continuousOn_const))

/-- `Fz` has a root in `[0, 1/(2τ)]`. -/
theorem exists_root (hN : 1 ≤ N) (hS : 0 < S) (hτ : 0 < τ) {p : ℝ × ℝ × ℝ} (hp : p ∈ Adm) :
    ∃ z ∈ Icc 0 (1 / (2 * τ)), Fz N S τ p z = 0 := by
  have h0 : (0:ℝ) ≤ 1 / (2 * τ) := div_nonneg zero_le_one (mul_nonneg zero_le_two hτ.le)
  have c : ContinuousOn (Fz N S τ p) (Icc 0 (1 / (2 * τ))) := by
    have := (continuousOn_Fz (τ := τ) hN hS).comp
      (continuousOn_const.prodMk continuousOn_id :
        ContinuousOn (fun z : ℝ => (p, z)) (Icc 0 (1 / (2 * τ)))) (fun _ _ => hp.1)
    exact this
  have lo : Fz N S τ p 0 ≤ 0 := by
    simp [Fz, rz_zero, hp.2.2.le]
  have hi : 0 ≤ Fz N S τ p (1 / (2 * τ)) := by
    have r1 : 1 ≤ rz N S τ p.1 (1 / (2 * τ)) := by
      have := two_tau_le_rz (N := N) hS hp.1 hτ h0
      rwa [mul_one_div_cancel (mul_pos two_pos hτ).ne'] at this
    have e := ez_nonneg hN hS hp.1 (1 / (2 * τ))
    unfold Fz
    exact add_nonneg (mul_nonneg hp.2.1 (div_nonneg (by linarith) (by linarith)))
      (mul_nonneg hp.2.2.le (by linarith))
  exact intermediate_value_Icc h0 c ⟨lo, hi⟩

open Classical in
/-- The root of `Fz`. -/
noncomputable def root (N S τ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  if h : ∃ z ∈ Icc 0 (1 / (2 * τ)), Fz N S τ p z = 0 then Classical.choose h else 0

theorem root_spec (hN : 1 ≤ N) (hS : 0 < S) (hτ : 0 < τ) {p : ℝ × ℝ × ℝ} (hp : p ∈ Adm) :
    0 < root N S τ p ∧ root N S τ p ≤ 1 / (2 * τ) ∧ Fz N S τ p (root N S τ p) = 0 ∧
      rz N S τ p.1 (root N S τ p) ≤ 1 ∧ (p.2.1 = 0 → rz N S τ p.1 (root N S τ p) = 1) := by
  have ex := exists_root hN hS hτ hp
  have e : root N S τ p = Classical.choose ex := dite_eq_left ex
  obtain ⟨mem, f0⟩ := Classical.choose_spec ex
  rw [← e] at mem f0
  have z0 : 0 < root N S τ p := by
    refine lt_of_le_of_ne mem.1 fun h => ?_
    rw [← h] at f0
    simp [Fz, rz_zero] at f0
    exact hp.2.2.ne' f0
  have ep := ez_nonneg hN hS hp.1 (root N S τ p)
  have rz0 : 0 ≤ rz N S τ p.1 (root N S τ p) :=
    le_trans (mul_nonneg (mul_nonneg zero_le_two hτ.le) z0.le)
      (two_tau_le_rz hS hp.1 hτ z0.le)
  have t0 : 0 ≤ p.2.1 * (rz N S τ p.1 (root N S τ p) / (1 + ez N S p.1 (root N S τ p))) :=
    mul_nonneg hp.2.1 (div_nonneg rz0 (by linarith))
  unfold Fz at f0
  refine ⟨z0, mem.2, f0, ?_, fun a0 => ?_⟩
  · by_contra h
    have := mul_pos hp.2.2 (show 0 < rz N S τ p.1 (root N S τ p) - 1 by linarith [not_le.mp h])
    linarith
  · rw [a0, zero_mul, zero_add] at f0
    have := (mul_eq_zero.mp f0).resolve_left hp.2.2.ne'
    linarith

theorem continuousOn_root (hN : 1 ≤ N) (hS : 0 < S) (hτ : 0 < τ) :
    ContinuousOn (root N S τ) Adm := by
  intro p hp
  obtain ⟨z0, _, f0, _⟩ := root_spec hN hS hτ hp
  set z := root N S τ p with hz
  have cont : ∀ y : ℝ, ContinuousWithinAt (fun p' => Fz N S τ p' y) Adm p := by
    intro y
    have c := (continuousOn_Fz (τ := τ) hN hS).comp
      (continuousOn_id.prodMk continuousOn_const :
        ContinuousOn (fun p' : ℝ × ℝ × ℝ => (p', y)) Adm) (fun p' hp' => hp'.1)
    exact c p hp
  have mono := strictMono_Fz hN hS hτ hp
  unfold ContinuousWithinAt
  rw [← hz, tendsto_order]
  constructor
  · intro a ha
    set y := max a (z / 2) with hy
    have y0 : 0 ≤ y := le_trans (by linarith) (le_max_right _ _)
    have yz : y < z := max_lt ha (by linarith)
    have neg : Fz N S τ p y < 0 := f0 ▸ mono y0 z0.le yz
    filter_upwards [(cont y).eventually_lt_const neg, self_mem_nhdsWithin] with p' h hp'
    obtain ⟨z0', _, f0', _⟩ := root_spec hN hS hτ hp'
    refine lt_of_le_of_lt (le_max_left a (z / 2)) ?_
    by_contra hc
    have := (strictMono_Fz hN hS hτ hp').monotoneOn z0'.le y0 (not_lt.mp hc)
    rw [f0'] at this
    linarith
  · intro a ha
    have a0 : 0 ≤ a := by linarith
    have pos : 0 < Fz N S τ p a := f0 ▸ mono z0.le a0 ha
    filter_upwards [(cont a).eventually_const_lt pos, self_mem_nhdsWithin] with p' h hp'
    obtain ⟨z0', _, f0', _⟩ := root_spec hN hS hτ hp'
    by_contra hc
    have := (strictMono_Fz hN hS hτ hp').monotoneOn a0 z0'.le (not_lt.mp hc)
    rw [f0'] at this
    linarith

end

/-! ### The orbit -/

section

variable (α q S iot τ N g0 : ℝ)

/-- `γ'` after one batch from the state `s = (g, z)`. -/
noncomputable def gm' (s : ℝ × ℝ) : ℝ := gm α iot (fz N S (gm α iot s.1) s.2 * gm α iot s.1)

/-- `ψ = 1 - η - r` at the state `s`. -/
noncomputable def psz (s : ℝ × ℝ) : ℝ :=
  1 - ez N S (gm α iot s.1) s.2 - rz N S τ (gm α iot s.1) s.2

/-- The parameters of the equation for the next order size. -/
noncomputable def par (s : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (gm' α S iot N s, max (psz α S iot τ N s) 0,
    q * (α ^ 2 * (fz N S (gm α iot s.1) s.2 * gm α iot s.1) / gm' α S iot N s) *
      fz N S (gm α iot s.1) s.2 * rz N S τ (gm α iot s.1) s.2)

/-- One batch forward. -/
noncomputable def step (s : ℝ × ℝ) : ℝ × ℝ :=
  (fz N S (gm α iot s.1) s.2 * gm α iot s.1, root N S τ (par α q S iot τ N s))

/-- The orbit with first order size `t`. -/
noncomputable def orb (t : ℝ) : ℕ → ℝ × ℝ
  | 0 => (g0, t)
  | n + 1 => step α q S iot τ N (orb t n)

end

/-- The hypotheses on the primitives. -/
structure Prim (α q S iot τ N g0 : ℝ) : Prop where
  α_pos : 0 < α
  α_le : α ≤ 1
  q_pos : 0 < q
  q_lt : q < 1
  S_pos : 0 < S
  iot_nonneg : 0 ≤ iot
  τ_pos : 0 < τ
  N_one : 1 ≤ N
  g0_pos : 0 < g0

section

variable {α q S iot τ N g0 : ℝ}

theorem gm_pos (h : Prim α q S iot τ N g0) {g : ℝ} (hg : 0 < g) : 0 < gm α iot g :=
  add_pos_of_pos_of_nonneg (mul_pos (pow_pos h.α_pos 2) hg) h.iot_nonneg

theorem fz_pos (h : Prim α q S iot τ N g0) {γ : ℝ} (hγ : 0 < γ) (z : ℝ) : 0 < fz N S γ z :=
  div_pos h.S_pos (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hγ.le) h.S_pos)

theorem fz_le_one (h : Prim α q S iot τ N g0) {γ : ℝ} (hγ : 0 < γ) (z : ℝ) : fz N S γ z ≤ 1 := by
  unfold fz
  have := mul_nonneg (sq_nonneg (N * z)) hγ.le
  rw [div_le_one (by linarith [h.S_pos])]
  linarith

theorem rz_pos (h : Prim α q S iot τ N g0) {γ z : ℝ} (hγ : 0 < γ) (hz : 0 < z) :
    0 < rz N S τ γ z :=
  lt_of_lt_of_le (mul_pos (mul_pos two_pos h.τ_pos) hz)
    (two_tau_le_rz h.S_pos hγ h.τ_pos hz.le)

/-- The state `s` is positive in both entries. -/
def Pos (s : ℝ × ℝ) : Prop := 0 < s.1 ∧ 0 < s.2

theorem par_mem (h : Prim α q S iot τ N g0) {s : ℝ × ℝ} (hs : Pos s) :
    par α q S iot τ N s ∈ Adm := by
  have G := gm_pos h hs.1
  have g1 : 0 < fz N S (gm α iot s.1) s.2 * gm α iot s.1 := mul_pos (fz_pos h G _) G
  have G' : 0 < gm' α S iot N s := gm_pos h g1
  refine ⟨G', le_max_right _ _, ?_⟩
  exact mul_pos (mul_pos (mul_pos h.q_pos
    (div_pos (mul_pos (pow_pos h.α_pos 2) g1) G')) (fz_pos h G _)) (rz_pos h G hs.2)

theorem step_pos (h : Prim α q S iot τ N g0) {s : ℝ × ℝ} (hs : Pos s) :
    Pos (step α q S iot τ N s) := by
  have G := gm_pos h hs.1
  exact ⟨mul_pos (fz_pos h G _) G,
    (root_spec h.N_one h.S_pos h.τ_pos (par_mem h hs)).1⟩

theorem orb_pos (h : Prim α q S iot τ N g0) {t : ℝ} (ht : 0 < t) :
    ∀ n, Pos (orb α q S iot τ N g0 t n)
  | 0 => ⟨h.g0_pos, ht⟩
  | n + 1 => step_pos h (orb_pos h ht n)

/-- The next order size has `r ≤ 1`, and `r = 1` if `ψ ≤ 0`. -/
theorem step_r (h : Prim α q S iot τ N g0) {s : ℝ × ℝ} (hs : Pos s) :
    rz N S τ (gm α iot (step α q S iot τ N s).1) (step α q S iot τ N s).2 ≤ 1 ∧
      (psz α S iot τ N s ≤ 0 →
        rz N S τ (gm α iot (step α q S iot τ N s).1) (step α q S iot τ N s).2 = 1) ∧
      (step α q S iot τ N s).2 ≤ 1 / (2 * τ) := by
  have r := root_spec h.N_one h.S_pos h.τ_pos (par_mem h hs)
  refine ⟨r.2.2.2.1, fun ψ0 => r.2.2.2.2 ?_, r.2.1⟩
  show max (psz α S iot τ N s) 0 = 0
  exact max_eq_right ψ0

/-- Once `ψ ≤ 0` it stays negative. -/
theorem psz_step_neg (h : Prim α q S iot τ N g0) {s : ℝ × ℝ} (hs : Pos s)
    (hψ : psz α S iot τ N s ≤ 0) : psz α S iot τ N (step α q S iot τ N s) < 0 := by
  have r := (step_r h hs).2.1 hψ
  have p := step_pos h hs
  have G := gm_pos h p.1
  have e : 0 < ez N S (gm α iot (step α q S iot τ N s).1) (step α q S iot τ N s).2 :=
    div_pos (mul_pos (mul_pos (by linarith [h.N_one]) (pow_pos p.2 2)) G) h.S_pos
  unfold psz
  rw [r]
  linarith

theorem psz_neg_of_le (h : Prim α q S iot τ N g0) {t : ℝ} (ht : 0 < t) {m : ℕ}
    (hm : psz α S iot τ N (orb α q S iot τ N g0 t m) ≤ 0) :
    ∀ k, psz α S iot τ N (orb α q S iot τ N g0 t (m + (k + 1))) < 0
  | 0 => psz_step_neg h (orb_pos h ht m) hm
  | k + 1 => psz_step_neg h (orb_pos h ht _) (psz_neg_of_le h ht hm k).le

/-! ### Continuity in the first order size -/

theorem continuousOn_orb (h : Prim α q S iot τ N g0) :
    ∀ n, ContinuousOn (fun t => orb α q S iot τ N g0 t n) (Ioi 0)
  | 0 => by
    change ContinuousOn (fun t : ℝ => (g0, t)) (Ioi 0)
    fun_prop
  | n + 1 => by
    have ih := continuousOn_orb h n
    have cg : ContinuousOn (fun t => (orb α q S iot τ N g0 t n).1) (Ioi 0) :=
      continuous_fst.comp_continuousOn ih
    have cz : ContinuousOn (fun t => (orb α q S iot τ N g0 t n).2) (Ioi 0) :=
      continuous_snd.comp_continuousOn ih
    have pos : ∀ t ∈ Ioi (0:ℝ), Pos (orb α q S iot τ N g0 t n) :=
      fun t ht => orb_pos h ht n
    have G : ∀ t ∈ Ioi (0:ℝ), 0 < gm α iot (orb α q S iot τ N g0 t n).1 :=
      fun t ht => gm_pos h (pos t ht).1
    have cG : ContinuousOn (fun t => gm α iot (orb α q S iot τ N g0 t n).1) (Ioi 0) :=
      (cg.const_mul (α ^ 2)).add continuousOn_const
    have cD : ContinuousOn (fun t => (N * (orb α q S iot τ N g0 t n).2) ^ 2 *
        gm α iot (orb α q S iot τ N g0 t n).1 + S) (Ioi 0) :=
      (((cz.const_mul N).pow 2).mul cG).add continuousOn_const
    have cf : ContinuousOn (fun t => fz N S (gm α iot (orb α q S iot τ N g0 t n).1)
        (orb α q S iot τ N g0 t n).2) (Ioi 0) := by
      refine continuousOn_const.div cD fun t ht => ?_
      exact (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (G t ht).le) h.S_pos).ne'
    have cg1 := cf.mul cG
    have cG' : ContinuousOn (fun t => gm' α S iot N (orb α q S iot τ N g0 t n)) (Ioi 0) :=
      (cg1.const_mul (α ^ 2)).add continuousOn_const
    have cr : ContinuousOn (fun t => rz N S τ (gm α iot (orb α q S iot τ N g0 t n).1)
        (orb α q S iot τ N g0 t n).2) (Ioi 0) :=
      ((cz.const_mul (2 * τ)).mul cD).div_const S
    have ce : ContinuousOn (fun t => ez N S (gm α iot (orb α q S iot τ N g0 t n).1)
        (orb α q S iot τ N g0 t n).2) (Ioi 0) :=
      (((cz.pow 2).const_mul N).mul cG).div_const S
    have cψ : ContinuousOn (fun t => psz α S iot τ N (orb α q S iot τ N g0 t n)) (Ioi 0) :=
      (continuousOn_const.sub ce).sub cr
    have cpar : ContinuousOn (fun t => par α q S iot τ N (orb α q S iot τ N g0 t n)) (Ioi 0) := by
      refine cG'.prodMk ((cψ.sup continuousOn_const).prodMk ?_)
      refine ((((cg1.const_mul (α ^ 2)).div cG' fun t ht => ?_).const_mul q).mul cf).mul cr
      exact (gm_pos h (mul_pos (fz_pos h (G t ht) _) (G t ht))).ne'
    have croot := (continuousOn_root h.N_one h.S_pos h.τ_pos).comp cpar
      (fun t ht => par_mem h (pos t ht))
    exact cg1.prodMk croot

theorem continuousOn_psz (h : Prim α q S iot τ N g0) (n : ℕ) :
    ContinuousOn (fun t => psz α S iot τ N (orb α q S iot τ N g0 t n)) (Ioi 0) := by
  have c : Continuous (psz α S iot τ N) := by
    change Continuous fun s : ℝ × ℝ => 1 - N * s.2 ^ 2 * (α ^ 2 * s.1 + iot) / S -
      2 * τ * s.2 * ((N * s.2) ^ 2 * (α ^ 2 * s.1 + iot) + S) / S
    fun_prop
  exact c.comp_continuousOn (continuousOn_orb h n)

/-! ### Small first orders -/

/-- A bound for `g_n` along any orbit. -/
theorem g_le (h : Prim α q S iot τ N g0) {t : ℝ} (ht : 0 < t) :
    ∀ n : ℕ, (orb α q S iot τ N g0 t n).1 ≤ g0 + n * iot
  | 0 => by simp [orb]
  | n + 1 => by
    have p := orb_pos h ht n
    have G := gm_pos h p.1
    have a : (orb α q S iot τ N g0 t (n + 1)).1 ≤ gm α iot (orb α q S iot τ N g0 t n).1 :=
      mul_le_of_le_one_left G.le (fz_le_one h G _)
    have b : gm α iot (orb α q S iot τ N g0 t n).1 ≤ (orb α q S iot τ N g0 t n).1 + iot := by
      have := mul_le_of_le_one_left p.1.le (pow_le_one₀ h.α_pos.le h.α_le (n := 2))
      unfold gm; linarith
    have := g_le h ht n
    push_cast
    linarith

/-- As the first order size tends to zero, every later order size tends to zero and `ψ → 1`. -/
theorem tendsto_small (h : Prim α q S iot τ N g0) (n : ℕ) :
    Tendsto (fun t => (orb α q S iot τ N g0 t n).2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => rz N S τ (gm α iot (orb α q S iot τ N g0 t n).1)
        (orb α q S iot τ N g0 t n).2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => psz α S iot τ N (orb α q S iot τ N g0 t n)) (𝓝[>] 0) (𝓝 1) := by
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  -- the second and third statements follow from the first
  have rest : ∀ n, Tendsto (fun t => (orb α q S iot τ N g0 t n).2) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun t => rz N S τ (gm α iot (orb α q S iot τ N g0 t n).1)
        (orb α q S iot τ N g0 t n).2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => psz α S iot τ N (orb α q S iot τ N g0 t n)) (𝓝[>] 0) (𝓝 1) := by
    intro n hz
    set Γ := α ^ 2 * (g0 + n * iot) + iot with hΓ
    have N0 : 0 ≤ N := by linarith [h.N_one]
    have bnd : ∀ᶠ t in 𝓝[>] (0:ℝ),
        rz N S τ (gm α iot (orb α q S iot τ N g0 t n).1) (orb α q S iot τ N g0 t n).2 ≤
          rz N S τ Γ (orb α q S iot τ N g0 t n).2 ∧
        ez N S (gm α iot (orb α q S iot τ N g0 t n).1) (orb α q S iot τ N g0 t n).2 ≤
          ez N S Γ (orb α q S iot τ N g0 t n).2 ∧
        0 ≤ rz N S τ (gm α iot (orb α q S iot τ N g0 t n).1) (orb α q S iot τ N g0 t n).2 ∧
        0 ≤ ez N S (gm α iot (orb α q S iot τ N g0 t n).1) (orb α q S iot τ N g0 t n).2 := by
      filter_upwards [pos] with t ht
      have p := orb_pos h ht n
      have G := gm_pos h p.1
      have le : gm α iot (orb α q S iot τ N g0 t n).1 ≤ Γ := by
        have := mul_le_mul_of_nonneg_left (g_le h ht n) (sq_nonneg α)
        unfold gm; rw [hΓ]; linarith
      refine ⟨?_, ?_, (rz_pos h G p.2).le, ez_nonneg h.N_one h.S_pos G _⟩
      · unfold rz
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (mul_nonneg zero_le_two h.τ_pos.le) p.2.le)) h.S_pos.le
        linarith [mul_le_mul_of_nonneg_left le (sq_nonneg (N * (orb α q S iot τ N g0 t n).2))]
      · unfold ez
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le
          (mul_nonneg N0 (sq_nonneg _))) h.S_pos.le
    have cr : Continuous fun z : ℝ => rz N S τ Γ z := by unfold rz; fun_prop
    have ce : Continuous fun z : ℝ => ez N S Γ z := by unfold ez; fun_prop
    have lr : Tendsto (fun t => rz N S τ Γ (orb α q S iot τ N g0 t n).2) (𝓝[>] 0) (𝓝 0) := by
      have := (cr.tendsto 0).comp hz
      rwa [rz_zero] at this
    have le : Tendsto (fun t => ez N S Γ (orb α q S iot τ N g0 t n).2) (𝓝[>] 0) (𝓝 0) := by
      have := (ce.tendsto 0).comp hz
      rwa [show ez N S Γ 0 = 0 by simp [ez]] at this
    have r0 : Tendsto (fun t => rz N S τ (gm α iot (orb α q S iot τ N g0 t n).1)
        (orb α q S iot τ N g0 t n).2) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero' (bnd.mono fun t b => b.2.2.1) (bnd.mono fun t b => b.1) lr
    have e0 : Tendsto (fun t => ez N S (gm α iot (orb α q S iot τ N g0 t n).1)
        (orb α q S iot τ N g0 t n).2) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero' (bnd.mono fun t b => b.2.2.2) (bnd.mono fun t b => b.2.1) le
    refine ⟨r0, ?_⟩
    have := (tendsto_const_nhds (x := (1:ℝ))).sub e0 |>.sub r0
    simpa [psz] using this
  have first : ∀ n, Tendsto (fun t => (orb α q S iot τ N g0 t n).2) (𝓝[>] 0) (𝓝 0) := by
    intro n
    induction n with
    | zero => exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    | succ n ih =>
      obtain ⟨hr, hψ⟩ := rest n ih
      have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 / 2 < psz α S iot τ N (orb α q S iot τ N g0 t n) :=
        hψ.eventually_const_lt (by norm_num)
      have bnd : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ (orb α q S iot τ N g0 t (n + 1)).2 ∧
          (orb α q S iot τ N g0 t (n + 1)).2 ≤
            rz N S τ (gm α iot (orb α q S iot τ N g0 t n).1)
              (orb α q S iot τ N g0 t n).2 / τ := by
        filter_upwards [pos, ev] with t ht hψt
        have p := orb_pos h ht n
        have G := gm_pos h p.1
        have mem := par_mem h p
        have rs := root_spec h.N_one h.S_pos h.τ_pos mem
        set z' := root N S τ (par α q S iot τ N (orb α q S iot τ N g0 t n)) with hz'
        change 0 ≤ z' ∧ z' ≤ _
        refine ⟨rs.1.le, ?_⟩
        set p' := par α q S iot τ N (orb α q S iot τ N g0 t n) with hp'
        have f0 := rs.2.2.1
        unfold Fz at f0
        have a : 1 / 2 ≤ p'.2.1 := le_trans hψt.le (le_max_left _ _)
        have r' : 0 ≤ rz N S τ p'.1 z' :=
          le_trans (mul_nonneg (mul_nonneg zero_le_two h.τ_pos.le) rs.1.le)
            (two_tau_le_rz h.S_pos mem.1 h.τ_pos rs.1.le)
        have low : 2 * τ * z' ≤ rz N S τ p'.1 z' / (1 + ez N S p'.1 z') := by
          rw [rz_div h.N_one h.S_pos mem.1]
          have N0 : 0 ≤ N := by linarith [h.N_one]
          have d : 0 < S + N * z' ^ 2 * p'.1 :=
            add_pos_of_pos_of_nonneg h.S_pos
              (mul_nonneg (mul_nonneg N0 (sq_nonneg _)) mem.1.le)
          rw [le_div_iff₀ d]
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg zero_le_two h.τ_pos.le) rs.1.le)
          have : N * z' ^ 2 ≤ (N * z') ^ 2 := by
            have := mul_le_mul_of_nonneg_right (le_self_pow₀ h.N_one two_ne_zero) (sq_nonneg z')
            rw [mul_pow]; exact this
          linarith [mul_le_mul_of_nonneg_right this mem.1.le]
        have bnonneg := mem.2.2.le
        have m1 : 1 / 2 * (2 * τ * z') ≤ p'.2.1 * (rz N S τ p'.1 z' / (1 + ez N S p'.1 z')) :=
          mul_le_mul a low (mul_nonneg (mul_nonneg zero_le_two h.τ_pos.le) rs.1.le)
            (le_trans (by norm_num) a)
        have m2 : τ * z' ≤ p'.2.2 := by
          have := mul_nonneg bnonneg r'
          linarith
        have b_le : p'.2.2 ≤ rz N S τ (gm α iot (orb α q S iot τ N g0 t n).1)
            (orb α q S iot τ N g0 t n).2 := by
          have g1 : 0 < fz N S (gm α iot (orb α q S iot τ N g0 t n).1)
              (orb α q S iot τ N g0 t n).2 * gm α iot (orb α q S iot τ N g0 t n).1 :=
            mul_pos (fz_pos h G _) G
          have G' := gm_pos h g1
          have v1 : α ^ 2 * (fz N S (gm α iot (orb α q S iot τ N g0 t n).1)
              (orb α q S iot τ N g0 t n).2 * gm α iot (orb α q S iot τ N g0 t n).1) /
              gm' α S iot N (orb α q S iot τ N g0 t n) ≤ 1 := by
            unfold gm'
            rw [div_le_one G']
            unfold gm
            linarith [h.iot_nonneg]
          have v0 : 0 ≤ α ^ 2 * (fz N S (gm α iot (orb α q S iot τ N g0 t n).1)
              (orb α q S iot τ N g0 t n).2 * gm α iot (orb α q S iot τ N g0 t n).1) /
              gm' α S iot N (orb α q S iot τ N g0 t n) :=
            div_nonneg (mul_nonneg (sq_nonneg _) g1.le) G'.le
          have qv := (mul_le_of_le_one_left v0 h.q_lt.le).trans v1
          have qvf := (mul_le_of_le_one_left (fz_pos h G (orb α q S iot τ N g0 t n).2).le qv).trans
            (fz_le_one h G _)
          exact mul_le_of_le_one_left (rz_pos h G p.2).le qvf
        rw [le_div_iff₀ h.τ_pos]
        linarith
      have lim := hr.div_const τ
      rw [zero_div] at lim
      exact squeeze_zero' (bnd.mono fun t b => b.1) (bnd.mono fun t b => b.2) lim
  exact ⟨first n, rest n (first n)⟩

/-! ### The finite horizon -/

/-- For each horizon `M` there is a first order size whose orbit has `ψ > 0` before `M` and
`ψ = 0` at `M`. -/
theorem exists_horizon (h : Prim α q S iot τ N g0) (M : ℕ) :
    ∃ t : ℝ, 0 < t ∧ psz α S iot τ N (orb α q S iot τ N g0 t M) = 0 ∧
      (∀ n < M, 0 < psz α S iot τ N (orb α q S iot τ N g0 t n)) ∧
      ∀ n ≤ M, rz N S τ (gm α iot (orb α q S iot τ N g0 t n).1)
        (orb α q S iot τ N g0 t n).2 ≤ 1 := by
  set tb : ℝ := 1 / (2 * τ) with htb
  have tb0 : 0 < tb := div_pos one_pos (mul_pos two_pos h.τ_pos)
  have G0 := gm_pos h h.g0_pos
  have neg0 : psz α S iot τ N (orb α q S iot τ N g0 tb 0) < 0 := by
    have r1 : 1 ≤ rz N S τ (gm α iot g0) tb := by
      have := two_tau_le_rz (N := N) h.S_pos G0 h.τ_pos tb0.le
      rwa [htb, mul_one_div_cancel (mul_pos two_pos h.τ_pos).ne'] at this
    have e : 0 < ez N S (gm α iot g0) tb :=
      div_pos (mul_pos (mul_pos (by linarith [h.N_one]) (pow_pos tb0 2)) G0) h.S_pos
    show 1 - ez N S (gm α iot g0) tb - rz N S τ (gm α iot g0) tb < 0
    linarith
  have negM : psz α S iot τ N (orb α q S iot τ N g0 tb M) < 0 := by
    cases M with
    | zero => exact neg0
    | succ k =>
      have := psz_neg_of_le h tb0 neg0.le k
      rwa [Nat.zero_add] at this
  obtain ⟨t1, t1pos, t1lt, t1ψ⟩ : ∃ t1 : ℝ, 0 < t1 ∧ t1 ≤ tb ∧
      0 < psz α S iot τ N (orb α q S iot τ N g0 t1 M) := by
    have ev := (tendsto_small h M).2.2.eventually_const_lt (show (0:ℝ) < 1 by norm_num)
    have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ tb :=
      (eventually_le_nhds tb0).filter_mono nhdsWithin_le_nhds
    have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, a, b, c⟩ := (pos.and (small.and ev)).exists
    exact ⟨t, a, b, c⟩
  have cont : ContinuousOn (fun t => psz α S iot τ N (orb α q S iot τ N g0 t M)) (Icc t1 tb) :=
    (continuousOn_psz h M).mono fun t ht => lt_of_lt_of_le t1pos ht.1
  obtain ⟨t, mem, ht⟩ := intermediate_value_Icc' t1lt cont ⟨negM.le, t1ψ.le⟩
  have t0 : 0 < t := lt_of_lt_of_le t1pos mem.1
  have before : ∀ n < M, 0 < psz α S iot τ N (orb α q S iot τ N g0 t n) := by
    intro n hn
    by_contra hc
    have := psz_neg_of_le h t0 (not_lt.mp hc) (M - n - 1)
    rw [show n + (M - n - 1 + 1) = M by omega] at this
    exact absurd ht this.ne
  refine ⟨t, t0, ht, before, fun n hn => ?_⟩
  cases n with
  | zero =>
    have ψ0 : 0 ≤ psz α S iot τ N (orb α q S iot τ N g0 t 0) := by
      cases M with
      | zero => exact ht.ge
      | succ k => exact (before 0 (Nat.succ_pos k)).le
    have e : 0 ≤ ez N S (gm α iot g0) t := ez_nonneg h.N_one h.S_pos G0 _
    have : psz α S iot τ N (orb α q S iot τ N g0 t 0) =
        1 - ez N S (gm α iot g0) t - rz N S τ (gm α iot g0) t := rfl
    change rz N S τ (gm α iot g0) t ≤ 1
    linarith
  | succ n => exact (step_r h (orb_pos h t0 n)).1

end

/-! ### The limit -/

section

variable (α S iot N : ℝ)

/-- `λ` as a function of `(g, z)`. -/
noncomputable def lz (g z : ℝ) : ℝ := N * z * gm α iot g / ((N * z) ^ 2 * gm α iot g + S)

end

section

variable {α q S iot τ N g0 : ℝ}

/-- The finite-horizon solution: the equations of `jbs:eq:path` at all batches up to `M`,
with `v n = (g_n, z_n, A_n)`. -/
def Eqs (α q S iot τ N : ℝ) (v : ℕ → ℝ × ℝ × ℝ) (n : ℕ) : Prop :=
  (v (n + 1)).1 = gm α iot (v n).1 * S / ((N * (v n).2.1) ^ 2 * gm α iot (v n).1 + S) ∧
  (v n).2.2 = (1 - lz α S iot N (v n).1 (v n).2.1 * (N * (v n).2.1) * ((N - 1) / N)) * (v n).2.1 -
    (lz α S iot N (v n).1 (v n).2.1 + τ) * (v n).2.1 ^ 2 +
    q * α ^ 2 * (v (n + 1)).2.2 * ((v (n + 1)).1 / gm α iot (v n).1) ^ 2 ∧
  2 * (lz α S iot N (v n).1 (v n).2.1 + τ -
      q * α ^ 2 * lz α S iot N (v n).1 (v n).2.1 ^ 2 * (v (n + 1)).2.2) * (v n).2.1 =
    (1 - lz α S iot N (v n).1 (v n).2.1 * (N * (v n).2.1) * ((N - 1) / N)) *
      (1 - 2 * (q * α ^ 2) * lz α S iot N (v n).1 (v n).2.1 * (v (n + 1)).2.2)

/-- Lower bound for `g_n` when `z ≤ 1/(2τ)`. -/
noncomputable def lo (α S iot τ N g0 : ℝ) : ℕ → ℝ
  | 0 => g0
  | n + 1 => fz N S (α ^ 2 * (g0 + n * iot) + iot) (1 / (2 * τ)) * (α ^ 2 * lo α S iot τ N g0 n)

theorem lo_pos (h : Prim α q S iot τ N g0) : ∀ n, 0 < lo α S iot τ N g0 n
  | 0 => h.g0_pos
  | n + 1 => by
    have G : 0 < α ^ 2 * (g0 + n * iot) + iot :=
      add_pos_of_pos_of_nonneg (mul_pos (pow_pos h.α_pos 2)
        (add_pos_of_pos_of_nonneg h.g0_pos (mul_nonneg (Nat.cast_nonneg _) h.iot_nonneg)))
        h.iot_nonneg
    exact mul_pos (fz_pos h G _) (mul_pos (pow_pos h.α_pos 2) (lo_pos h n))

theorem lo_le (h : Prim α q S iot τ N g0) {t : ℝ} (ht : 0 < t)
    (hz : ∀ n, (orb α q S iot τ N g0 t n).2 ≤ 1 / (2 * τ)) :
    ∀ n, lo α S iot τ N g0 n ≤ (orb α q S iot τ N g0 t n).1
  | 0 => le_rfl
  | n + 1 => by
    have p := orb_pos h ht n
    have G := gm_pos h p.1
    have Gle : gm α iot (orb α q S iot τ N g0 t n).1 ≤ α ^ 2 * (g0 + n * iot) + iot := by
      have := mul_le_mul_of_nonneg_left (g_le h ht n) (sq_nonneg α)
      unfold gm; linarith
    have N0 : 0 ≤ N := by linarith [h.N_one]
    have f : fz N S (α ^ 2 * (g0 + n * iot) + iot) (1 / (2 * τ)) ≤
        fz N S (gm α iot (orb α q S iot τ N g0 t n).1) (orb α q S iot τ N g0 t n).2 := by
      unfold fz
      have d : 0 < (N * (orb α q S iot τ N g0 t n).2) ^ 2 *
          gm α iot (orb α q S iot τ N g0 t n).1 + S :=
        add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) G.le) h.S_pos
      refine div_le_div_of_nonneg_left h.S_pos.le d (add_le_add ?_ le_rfl)
      exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg N0 p.2.le)
        (mul_le_mul_of_nonneg_left (hz n) N0) 2) Gle G.le (sq_nonneg _)
    have g : α ^ 2 * lo α S iot τ N g0 n ≤ gm α iot (orb α q S iot τ N g0 t n).1 := by
      have := mul_le_mul_of_nonneg_left (lo_le h ht hz n) (sq_nonneg α)
      unfold gm; linarith [h.iot_nonneg]
    exact mul_le_mul f g (mul_nonneg (sq_nonneg _) (lo_pos h n).le) (fz_pos h G _).le

/-- The box containing all finite-horizon solutions. -/
noncomputable def box (α q S iot τ N g0 : ℝ) : Set (ℕ → ℝ × ℝ × ℝ) :=
  Set.univ.pi fun n => Icc (lo α S iot τ N g0 n) (g0 + n * iot) ×ˢ
    (Icc 0 (1 / (2 * τ)) ×ˢ Icc 0 (1 / (2 * τ) / (1 - q * α ^ 2)))

theorem exists_finite (h : Prim α q S iot τ N g0) (M : ℕ) :
    ∃ v ∈ box α q S iot τ N g0, (v 0).1 = g0 ∧ ∀ n ≤ M, Eqs α q S iot τ N v n := by
  obtain ⟨t, t0, ψM, ψpos, rle⟩ := exists_horizon h M
  set o := orb α q S iot τ N g0 t with ho
  have N0 : 0 < N := by linarith [h.N_one]
  have P : ∀ n, Pos (o n) := orb_pos h t0
  have G : ∀ n, 0 < gm α iot (o n).1 := fun n => gm_pos h (P n).1
  have tb : ∀ n, rz N S τ (gm α iot (o n).1) (o n).2 ≤ 1 := by
    intro n
    cases n with
    | zero => exact rle 0 (Nat.zero_le _)
    | succ n => exact (step_r h (P n)).1
  have zle : ∀ n, (o n).2 ≤ 1 / (2 * τ) := by
    intro n
    have a := (two_tau_le_rz (N := N) h.S_pos (G n) h.τ_pos (P n).2.le).trans (tb n)
    rw [le_div_iff₀ (mul_pos two_pos h.τ_pos)]
    linarith
  -- the value function
  set lm : ℕ → ℝ := fun n => lz α S iot N (o n).1 (o n).2 with hlm
  set f : ℕ → ℝ := fun n => fz N S (gm α iot (o n).1) (o n).2 with hf
  set r : ℕ → ℝ := fun n => rz N S τ (gm α iot (o n).1) (o n).2 with hr
  set e : ℕ → ℝ := fun n => ez N S (gm α iot (o n).1) (o n).2 with he
  set th : ℕ → ℝ := fun n => 1 - lm n * (N * (o n).2) * ((N - 1) / N) with hth
  set A : ℕ → ℝ := fun n => if n ≤ M then th n * f n * (1 - r n) / (2 * lm n) else 0 with hA
  have D : ∀ n, 0 < (N * (o n).2) ^ 2 * gm α iot (o n).1 + S := fun n =>
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (G n).le) h.S_pos
  have lm0 : ∀ n, 0 < lm n := fun n =>
    div_pos (mul_pos (mul_pos N0 (P n).2) (G n)) (D n)
  have f0 : ∀ n, 0 < f n := fun n => fz_pos h (G n) _
  have f1 : ∀ n, f n ≤ 1 := fun n => fz_le_one h (G n) _
  have r0 : ∀ n, 0 ≤ r n := fun n => (rz_pos h (G n) (P n).2).le
  have gnext : ∀ n, (o (n + 1)).1 = f n * gm α iot (o n).1 := fun n => rfl
  have yf : ∀ n, 1 - f n = (N * (o n).2) ^ 2 * gm α iot (o n).1 /
      ((N * (o n).2) ^ 2 * gm α iot (o n).1 + S) := by
    intro n
    simp only [hf, fz]
    rw [one_sub_div (D n).ne', add_sub_cancel_right]
  have lzN : ∀ n, lm n * (o n).2 = (1 - f n) / N := by
    intro n
    rw [yf]
    simp only [hlm, lz]
    have := (D n).ne'
    have := N0.ne'
    field_simp
  have ef : ∀ n, e n * (N * f n) = 1 - f n := by
    intro n
    rw [yf]
    simp only [he, hf, ez, fz]
    have := (D n).ne'
    have := h.S_pos.ne'
    field_simp
  have rf : ∀ n, r n * f n = 2 * τ * (o n).2 := by
    intro n
    simp only [hr, hf, rz, fz]
    have d := (D n).ne'
    have := h.S_pos.ne'
    rw [div_mul_div_cancel₀ h.S_pos.ne', mul_div_cancel_right₀ _ d]
  have thf : ∀ n, th n = f n + (1 - f n) / N := by
    intro n
    have e1 : lm n * (N * (o n).2) = 1 - f n := by
      have a : lm n * (N * (o n).2) = N * (lm n * (o n).2) := by ring
      rw [a, lzN n, mul_div_cancel₀ _ N0.ne']
    simp only [hth]
    rw [e1]
    have := N0.ne'
    field_simp
    ring
  have th0 : ∀ n, 0 < th n := fun n => by
    rw [thf n]
    exact add_pos_of_pos_of_nonneg (f0 n) (div_nonneg (by linarith [f1 n]) N0.le)
  have th1 : ∀ n, th n ≤ 1 := fun n => by
    have : 0 ≤ lm n * (N * (o n).2) * ((N - 1) / N) :=
      mul_nonneg (mul_nonneg (lm0 n).le (mul_nonneg N0.le (P n).2.le))
        (div_nonneg (by linarith [h.N_one]) N0.le)
    simp only [hth]; linarith
  have thu : ∀ n, th n = f n * (1 + e n) := by
    intro n
    have a : (1 - f n) / N = e n * f n := by
      rw [div_eq_iff N0.ne']
      linear_combination -(ef n)
    rw [thf n, a]; ring
  have A0 : ∀ n, 0 ≤ A n := by
    intro n
    simp only [hA]
    split_ifs with hn
    · exact div_nonneg (mul_nonneg (mul_nonneg (th0 n).le (f0 n).le)
        (by have := rle n hn; simp only [hr]; linarith)) (mul_nonneg zero_le_two (lm0 n).le)
    · exact le_rfl
  -- `c₁ A_{n+1} = ψ_n / (2 λ_n)`
  have key : ∀ n ≤ M, 2 * (q * α ^ 2) * lm n * A (n + 1) = 1 - e n - r n := by
    intro n hn
    have ψe : psz α S iot τ N (o n) = 1 - e n - r n := rfl
    rcases hn.lt_or_eq with hlt | heq
    · have hn1 : n + 1 ≤ M := hlt
      have mem := par_mem h (P n)
      have rs := root_spec h.N_one h.S_pos h.τ_pos mem
      have F := rs.2.2.1
      set p := par α q S iot τ N (o n) with hp
      have z1 : root N S τ p = (o (n + 1)).2 := rfl
      have G1 : p.1 = gm α iot (o (n + 1)).1 := rfl
      have ψ0 := ψpos n hlt
      have a : p.2.1 = 1 - e n - r n := by
        show max (psz α S iot τ N (o n)) 0 = _
        rw [max_eq_left ψ0.le, ψe]
      have b : p.2.2 = q * (α ^ 2 * (f n * gm α iot (o n).1) / gm α iot (o (n + 1)).1) *
          f n * r n := rfl
      rw [z1] at F
      unfold Fz at F
      rw [a, b, G1] at F
      change (1 - e n - r n) * (r (n + 1) / (1 + e (n + 1))) +
        q * (α ^ 2 * (f n * gm α iot (o n).1) / gm α iot (o (n + 1)).1) * f n * r n *
          (r (n + 1) - 1) = 0 at F
      have u0 : 0 < 1 + e (n + 1) := by
        have := ez_nonneg h.N_one h.S_pos (G (n + 1)) (o (n + 1)).2
        simp only [he]; linarith
      have lr : lm n / lm (n + 1) = (o n).2 * gm α iot (o n).1 * f n /
          ((o (n + 1)).2 * gm α iot (o (n + 1)).1 * f (n + 1)) := by
        simp only [hlm, hf, lz, fz]
        have := (D n).ne'
        have := (D (n + 1)).ne'
        have := N0.ne'
        have := h.S_pos.ne'
        have := (G n).ne'
        have := (G (n + 1)).ne'
        have := (P n).2.ne'
        have := (P (n + 1)).2.ne'
        field_simp
      have e1 : A (n + 1) = th (n + 1) * f (n + 1) * (1 - r (n + 1)) / (2 * lm (n + 1)) := by
        simp only [hA]; rw [ite_eq_left hn1]
      have e2 : 2 * (q * α ^ 2) * lm n * A (n + 1) =
          q * α ^ 2 * (lm n / lm (n + 1)) * (th (n + 1) * f (n + 1) * (1 - r (n + 1))) := by
        rw [e1]
        have := (lm0 (n + 1)).ne'
        field_simp
      rw [e2, lr, thu (n + 1)]
      have zz : ∀ k, (o k).2 = r k * f k / (2 * τ) := by
        intro k
        rw [eq_div_iff (mul_pos two_pos h.τ_pos).ne']
        linear_combination -(rf k)
      have := (f0 n).ne'
      have := (f0 (n + 1)).ne'
      have := (G (n + 1)).ne'
      have := (P (n + 1)).2.ne'
      have := u0.ne'
      have := h.τ_pos.ne'
      have F' : (1 - e n - r n) * r (n + 1) =
          q * (α ^ 2 * (f n * gm α iot (o n).1) / gm α iot (o (n + 1)).1) * f n * r n *
            (1 - r (n + 1)) * (1 + e (n + 1)) := by
        field_simp at F ⊢
        linear_combination F
      have r10 : r (n + 1) ≠ 0 := (rz_pos h (G (n + 1)) (P (n + 1)).2).ne'
      refine mul_right_cancel₀ r10 ?_
      rw [F']
      rw [zz n, zz (n + 1)]
      have := (f0 n).ne'
      field_simp
    · have e1 : A (n + 1) = 0 := by
        simp only [hA]; rw [ite_eq_right (by omega)]
      have z : 1 - e n - r n = 0 := by rw [← ψe, heq]; exact ψM
      rw [e1, mul_zero, z]
  have eqs : ∀ n ≤ M,
      A n = th n * (o n).2 - (lm n + τ) * (o n).2 ^ 2 +
        q * α ^ 2 * A (n + 1) * ((o (n + 1)).1 / gm α iot (o n).1) ^ 2 ∧
      2 * (lm n + τ - q * α ^ 2 * lm n ^ 2 * A (n + 1)) * (o n).2 =
        th n * (1 - 2 * (q * α ^ 2) * lm n * A (n + 1)) := by
    intro n hn
    have k := key n hn
    have c : q * α ^ 2 * A (n + 1) = (1 - e n - r n) / (2 * lm n) := by
      rw [eq_div_iff (mul_pos two_pos (lm0 n)).ne']
      linear_combination k
    have ratio : (o (n + 1)).1 / gm α iot (o n).1 = f n := by
      rw [gnext, mul_div_cancel_right₀ _ (G n).ne']
    have en : e n = (1 - f n) / (N * f n) := by
      rw [eq_div_iff (mul_pos N0 (f0 n)).ne']; exact ef n
    have zn : (o n).2 = (1 - f n) / (N * lm n) := by
      rw [eq_div_iff (mul_pos N0 (lm0 n)).ne']
      have := lzN n
      rw [eq_div_iff N0.ne'] at this
      linear_combination this
    have τn : τ * (o n).2 = r n * f n / 2 := by
      have := rf n; linear_combination -(1 / 2 : ℝ) * this
    have An : A n = th n * f n * (1 - r n) / (2 * lm n) := by
      simp only [hA]; rw [ite_eq_left hn]
    have τv : τ = r n * f n / (2 * (o n).2) := by
      rw [eq_div_iff (mul_pos two_pos (P n).2).ne']
      linear_combination 2 * τn
    have f1' : (1 - f n) ≠ 0 := by
      have := lzN n
      intro hc
      rw [hc, zero_div] at this
      exact (mul_pos (lm0 n) (P n).2).ne' this
    have := N0.ne'
    have := (lm0 n).ne'
    have := (f0 n).ne'
    constructor
    · rw [ratio, c, An, τv, en, thf n, zn]
      field_simp
      ring
    · have c' : q * α ^ 2 * lm n ^ 2 * A (n + 1) = lm n * (1 - e n - r n) / 2 := by
        have a : q * α ^ 2 * lm n ^ 2 * A (n + 1) = lm n ^ 2 * (q * α ^ 2 * A (n + 1)) := by ring
        rw [a, c]
        field_simp
      rw [c', k, τv, en, thf n, zn]
      field_simp
      ring
  -- bounds on `A`
  set B := 1 / (2 * τ) / (1 - q * α ^ 2) with hB
  have c1 : q * α ^ 2 < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right h.q_pos.le (pow_le_one₀ h.α_pos.le h.α_le)) h.q_lt
  have c0 : 0 ≤ q * α ^ 2 := mul_nonneg h.q_pos.le (sq_nonneg _)
  have B0 : 0 ≤ B := div_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two h.τ_pos.le))
    (by linarith)
  have eB : 1 / (2 * τ) + q * α ^ 2 * B = B := by
    have : 1 - q * α ^ 2 ≠ 0 := by linarith
    have := h.τ_pos.ne'
    rw [hB]; field_simp; ring
  have Ab : ∀ k n, n + k = M + 1 → A n ≤ B := by
    intro k
    induction k with
    | zero =>
      intro n hn
      simp only [hA]; rw [ite_eq_right (by omega)]; exact B0
    | succ k ih =>
      intro n hn
      have hnM : n ≤ M := by omega
      have a1 := ih (n + 1) (by omega)
      rw [(eqs n hnM).1]
      have t1 : th n * (o n).2 ≤ 1 / (2 * τ) :=
        (mul_le_of_le_one_left (P n).2.le (th1 n)).trans (zle n)
      have t2 : 0 ≤ (lm n + τ) * (o n).2 ^ 2 :=
        mul_nonneg (add_nonneg (lm0 n).le h.τ_pos.le) (sq_nonneg _)
      have ratio : (o (n + 1)).1 / gm α iot (o n).1 = f n := by
        rw [gnext, mul_div_cancel_right₀ _ (G n).ne']
      have t3 : q * α ^ 2 * A (n + 1) * ((o (n + 1)).1 / gm α iot (o n).1) ^ 2 ≤
          q * α ^ 2 * B := by
        rw [ratio]
        exact (mul_le_of_le_one_right (mul_nonneg c0 (A0 _))
          (pow_le_one₀ (f0 n).le (f1 n))).trans (mul_le_mul_of_nonneg_left a1 c0)
      linarith
  have Ab' : ∀ n, A n ≤ B := by
    intro n
    by_cases hn : n ≤ M
    · exact Ab (M + 1 - n) n (by omega)
    · simp only [hA]; rw [ite_eq_right hn]; exact B0
  refine ⟨fun n => ((o n).1, (o n).2, A n), ?_, rfl, fun n hn => ?_⟩
  · intro n _
    exact ⟨⟨lo_le h t0 zle n, g_le h t0 n⟩, ⟨(P n).2.le, zle n⟩, ⟨A0 n, Ab' n⟩⟩
  · refine ⟨?_, (eqs n hn).1, (eqs n hn).2⟩
    show (o (n + 1)).1 = _
    rw [gnext]
    simp only [hf, fz]
    ring

/-- A solution of the infinite system in the box. -/
theorem exists_limit (h : Prim α q S iot τ N g0) :
    ∃ v ∈ box α q S iot τ N g0, (v 0).1 = g0 ∧ ∀ n, Eqs α q S iot τ N v n := by
  choose u ubox u0 ueq using exists_finite h
  have comp : IsCompact (box α q S iot τ N g0) :=
    isCompact_univ_pi fun n => isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨v, vbox, φ, φmono, lim⟩ := comp.tendsto_subseq ubox
  have lim' : ∀ n, Tendsto (fun k => u (φ k) n) atTop (𝓝 (v n)) := fun n =>
    tendsto_pi_nhds.mp lim n
  have lg : ∀ n, Tendsto (fun k => (u (φ k) n).1) atTop (𝓝 (v n).1) := fun n =>
    (lim' n).fst_nhds
  have lz' : ∀ n, Tendsto (fun k => (u (φ k) n).2.1) atTop (𝓝 (v n).2.1) := fun n =>
    (lim' n).snd_nhds.fst_nhds
  have lA : ∀ n, Tendsto (fun k => (u (φ k) n).2.2) atTop (𝓝 (v n).2.2) := fun n =>
    (lim' n).snd_nhds.snd_nhds
  refine ⟨v, vbox, ?_, fun n => ?_⟩
  · refine tendsto_nhds_unique (lg 0) ?_
    simp only [u0]
    exact tendsto_const_nhds
  · have mem := vbox n (mem_univ n)
    have g0' : 0 < (v n).1 := lt_of_lt_of_le (lo_pos h n) mem.1.1
    have G : 0 < gm α iot (v n).1 := gm_pos h g0'
    have D : (N * (v n).2.1) ^ 2 * gm α iot (v n).1 + S ≠ 0 :=
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) G.le) h.S_pos).ne'
    have ev : ∀ᶠ k in atTop, Eqs α q S iot τ N (u (φ k)) n := by
      filter_upwards [eventually_ge_atTop n] with k hk
      exact ueq (φ k) n (hk.trans (φmono.id_le k))
    have lG : Tendsto (fun k => gm α iot (u (φ k) n).1) atTop (𝓝 (gm α iot (v n).1)) :=
      ((lg n).const_mul _).add_const _
    have lN := (lz' n).const_mul N
    have lD := (((lN.pow 2).mul lG).add_const S)
    have ll : Tendsto (fun k => lz α S iot N (u (φ k) n).1 (u (φ k) n).2.1) atTop
        (𝓝 (lz α S iot N (v n).1 (v n).2.1)) := (lN.mul lG).div lD D
    have lth := (tendsto_const_nhds (x := (1:ℝ))).sub ((ll.mul lN).mul_const ((N - 1) / N))
    refine ⟨?_, ?_, ?_⟩
    · exact tendsto_nhds_unique_of_eventuallyEq (lg (n + 1)) ((lG.mul_const S).div lD D)
        (ev.mono fun k e => e.1)
    · exact tendsto_nhds_unique_of_eventuallyEq (lA n)
        (((lth.mul (lz' n)).sub ((ll.add_const τ).mul ((lz' n).pow 2))).add
          (((lA (n + 1)).const_mul (q * α ^ 2)).mul (((lg (n + 1)).div lG G.ne').pow 2)))
        (ev.mono fun k e => e.2.1)
    · exact tendsto_nhds_unique_of_eventuallyEq
        ((((ll.add_const τ).sub (((ll.pow 2).const_mul (q * α ^ 2)).mul
          (lA (n + 1)))).const_mul 2).mul (lz' n))
        (lth.mul ((tendsto_const_nhds (x := (1:ℝ))).sub
          ((ll.const_mul (2 * (q * α ^ 2))).mul (lA (n + 1)))))
        (ev.mono fun k e => e.2.2)

end

end Exist

/-- **Existence of a transition path.** For all primitives there is a solution of
`jbs:eq:path` with prior gap `g₀` and `0 ≤ A_n ≤ (1/(2τ)) / (1 - qα²)`. -/
theorem exists_path (α q S iot τ : ℝ) (N : ℕ) (g0 : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hq : 0 < q) (hq1 : q < 1) (hS : 0 < S) (hi : 0 ≤ iot) (hτ : 0 < τ) (hN : 1 ≤ N)
    (hg : 0 < g0) :
    ∃ g z lam A : ℕ → ℝ, Path α q S iot τ N g z lam A ∧ g 0 = g0 ∧
      ∀ n, A n ≤ 1 / (2 * τ) / (1 - q * α ^ 2) := by
  have h : Exist.Prim α q S iot τ N g0 :=
    ⟨hα, hα1, hq, hq1, hS, hi, hτ, by exact_mod_cast hN, hg⟩
  obtain ⟨v, vbox, v0, ve⟩ := Exist.exists_limit h
  have mem : ∀ n, _ := fun n => vbox n (mem_univ n)
  have gpos : ∀ n, 0 < (v n).1 := fun n => lt_of_lt_of_le (Exist.lo_pos h n) (mem n).1.1
  have zpos : ∀ n, 0 < (v n).2.1 := by
    intro n
    refine lt_of_le_of_ne (mem n).2.1.1 fun hz => ?_
    have f := (ve n).2.2
    have l0 : Exist.lz α S iot N (v n).1 (v n).2.1 = 0 := by
      simp [Exist.lz, ← hz]
    rw [l0, ← hz] at f
    norm_num at f
  refine ⟨fun n => (v n).1, fun n => (v n).2.1,
    fun n => Exist.lz α S iot N (v n).1 (v n).2.1, fun n => (v n).2.2, ?_, v0,
    fun n => (mem n).2.2.2⟩
  exact
    { α_pos := hα
      α_le := hα1
      q_pos := hq
      q_lt := hq1
      S_pos := hS
      iot_nonneg := hi
      τ_pos := hτ
      N_pos := hN
      g0_pos := v0 ▸ hg
      z_pos := zpos
      A_nonneg := fun n => (mem n).2.2.1
      price := fun _ => rfl
      gap := fun n => (ve n).1
      value := fun n => (ve n).2.1
      foc := fun n => (ve n).2.2 }

/-- The strict second-order condition `υ_t > 0` holds on every solution. -/
theorem Path.upsilon_pos {α q S iot τ : ℝ} {N : ℕ} {g z lam A : ℕ → ℝ}
    (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    0 < lam n + τ - q * α ^ 2 * lam n ^ 2 * A (n + 1) := by
  have s := P.signs n
  have e : 2 * (q * α ^ 2) * lam n * A (n + 1) = 1 - et α iot N g n - rr α iot τ g z n :=
    (P.lemma_a n).2.1
  have eθ : 1 - lam n * (N * z n) * ((N - 1) / N) = th α iot N g n := by
    unfold th; rw [(P.bayes n).2.2.1]
  have f := P.foc n
  rw [eθ, e] at f
  have pos : 0 < th α iot N g n * (1 - (1 - et α iot N g n - rr α iot τ g z n)) :=
    mul_pos (P.th_pos n) (by linarith [s.1, s.2.1])
  rw [← f] at pos
  have := pos_of_mul_pos_left pos (P.z_pos n).le
  linarith

/-- **Non-vacuity of `mru:thm:N2`**: with `N ≥ 2` insiders, for every prior gap and every
capacity shadow price there is a solution with bounded `A` on which no square-summable round
trip pays. -/
theorem exists_path_no_round_trip (α q S iot τ : ℝ) (N : ℕ) (g0 : ℝ) (hα : 0 < α)
    (hα1 : α ≤ 1) (hq : 0 < q) (hq1 : q < 1) (hS : 0 < S) (hi : 0 ≤ iot) (hτ : 0 < τ)
    (hN : 2 ≤ N) (hg : 0 < g0) :
    ∃ g z lam A : ℕ → ℝ, Path α q S iot τ N g z lam A ∧ g 0 = g0 ∧
      (∀ n, A n ≤ 1 / (2 * τ) / (1 - q * α ^ 2)) ∧
      ∀ x : ℕ → ℝ, (Summable fun n => q ^ n * x n ^ 2) →
        Summable (term α q (th α iot N g) lam x) ∧
          Qform α q (th α iot N g) lam x ≤ 0 ∧
            (x ≠ 0 → Qform α q (th α iot N g) lam x < 0) := by
  obtain ⟨g, z, lam, A, P, g00, hA⟩ :=
    exists_path α q S iot τ N g0 hα hα1 hq hq1 hS hi hτ (by omega) hg
  exact ⟨g, z, lam, A, P, g00, hA, fun x hx => P.no_round_trip_N2_l2 hN _ hA x hx⟩

/-- **Non-vacuity of `igr:thm:lot`**: in the lot corner `ι = 0` there is a solution with
bounded `A` for every prior gap, and on it the gap certificate (G1) holds at every batch. -/
theorem exists_lot_path (α q S τ : ℝ) (N : ℕ) (g0 : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hq : 0 < q) (hq1 : q < 1) (hS : 0 < S) (hτ : 0 < τ) (hN : 1 ≤ N) (hg : 0 < g0) :
    ∃ g z lam A : ℕ → ℝ, Path α q S 0 τ N g z lam A ∧ g 0 = g0 ∧
      (∀ n, A n ≤ 1 / (2 * τ) / (1 - q * α ^ 2)) ∧
      (∀ n, q * α ^ 2 * th α 0 N g (n + 1) * phi α 0 g n * g (n + 1) ≤ g (n + 2)) := by
  obtain ⟨g, z, lam, A, P, g00, hA⟩ :=
    exists_path α q S 0 τ N g0 hα hα1 hq hq1 hS le_rfl hτ hN hg
  exact ⟨g, z, lam, A, P, g00, hA, P.lot_corner.1⟩

end FamaV400.JacobiLot
