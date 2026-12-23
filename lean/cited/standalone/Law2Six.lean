import Mathlib

/-!
# Law II, Theorems 6 / 6′ (free entry): the algebraic core

Source: `law2-corr/THEOREM.md` Thm 6, 6′ (premise (M′)); objections `redteam-m5/rt5-law2corr` O1.
Formalised (over ℝ, finite dimension `d`), from the *stated* zero-profit / entry-stopping
conditions: scalar `tr V* = 2θ`; `V*_k = min(V0_k, v)`, `v = 2θ/d`, coordinatewise in the eigenbasis;
`Σ_k min(V0_k, v) ≤ 2θ` with equality iff every `V0_k ≥ v`; matrix form `V ≤ vI ⇒ tr V ≤ 2θ`,
equality iff `V = vI` (interior case); and the paper's numerical counterexample.
Not in Lean: Kalman–Bucy / Riccati content producing `V(T)`, the information bound (T4), existence
of `T*` and of a pure unit-level equilibrium (see FIDELITY.md [V]).
-/
namespace Fama.ThmJ.Law2Six

open Finset
noncomputable section

/-! ### Theorem 6 (scalar tolerance): zero profit ⇒ `tr V = 2θ` -/

/-- Net profit of capital `T`: `G(T) − θ T` with `G(T) = T · (tr V(T))/2`. Zero profit at `T*>0`
(free entry) gives `tr V = 2θ`, whatever the noise covariance that produced `V`. -/
theorem scalar_floor (T trV θ : ℝ) (hT : 0 < T) (hzero : T * (trV / 2) = θ * T) :
    trV = 2 * θ := by
  have : trV / 2 = θ := by
    have := mul_right_cancel₀ hT.ne' (by linarith : (trV / 2) * T = θ * T)
    exact this
  linarith

/-- Converse: `tr V = 2θ` is zero profit for every `T`. -/
theorem scalar_zero_profit (T trV θ : ℝ) (h : trV = 2 * θ) : T * (trV / 2) = θ * T := by
  rw [h]; ring

/-! ### Theorem 6′(b), commuting case: water-filling `V*_k = min(V0_k, 2θ/d)` -/

variable {d : ℕ}

/-- Hypotheses (M′) in the eigenbasis of `V`: `V0 k` record-only error, `V k` equilibrium error,
`t k` the tolerance placed on direction `k`, `v = 2θ/d` the entry-stopping level.
(i) information never raises error `V k ≤ V0 k`; (ii) entry stops: `V k ≤ v`;
(iii) active direction (`t k > 0`) ⇒ zero profit `V k = v`; (iv) inactive (`t k = 0`) ⇒ no
information bought: `V k = V0 k`. -/
structure Equil (V0 V t : Fin d → ℝ) (v : ℝ) : Prop where
  le_rec : ∀ k, V k ≤ V0 k
  stop : ∀ k, V k ≤ v
  active : ∀ k, 0 < t k → V k = v
  inactive : ∀ k, t k = 0 → V k = V0 k
  tnn : ∀ k, 0 ≤ t k

/-- **Water-filling**: `V*_k = min(V0_k, v)` coordinatewise. -/
theorem waterfill {V0 V t : Fin d → ℝ} {v : ℝ} (h : Equil V0 V t v) (k : Fin d) :
    V k = min (V0 k) v := by
  rcases (h.tnn k).lt_or_eq with hk | hk
  · have e := h.active k hk
    have := h.le_rec k
    rw [e] at this ⊢
    exact (min_eq_right this).symm
  · have e := h.inactive k hk.symm
    have := h.stop k
    rw [e] at this ⊢
    exact (min_eq_left this).symm

/-- **Floor**: `tr V* = Σ_k min(V0_k, 2θ/d) ≤ 2θ` (`d > 0`, `v = 2θ/d`). -/
theorem floor_sum_le {V0 V t : Fin d → ℝ} {θ : ℝ} (hd : 0 < d)
    (h : Equil V0 V t (2 * θ / d)) :
    ∑ k, V k = ∑ k, min (V0 k) (2 * θ / d) ∧ ∑ k, V k ≤ 2 * θ := by
  have e : ∑ k, V k = ∑ k, min (V0 k) (2 * θ / d) := sum_congr rfl fun k _ => waterfill h k
  refine ⟨e, ?_⟩
  rw [e]
  calc ∑ k, min (V0 k) (2 * θ / d) ≤ ∑ _k : Fin d, (2 * θ / d) :=
        sum_le_sum fun k _ => min_le_right _ _
    _ = 2 * θ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Equality `tr V* = 2θ` iff every direction can be driven to `v`, i.e. `V0_k ≥ v` for all `k`
(all directions active); otherwise strictly below. -/
theorem floor_eq_iff {V0 : Fin d → ℝ} {θ : ℝ} (hd : 0 < d) :
    ∑ k, min (V0 k) (2 * θ / d) = 2 * θ ↔ ∀ k, 2 * θ / d ≤ V0 k := by
  have hc : ∑ _k : Fin d, (2 * θ / d) = 2 * θ := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  constructor
  · intro h k
    by_contra hk
    push Not at hk
    have hlt : ∑ k, min (V0 k) (2 * θ / d) < ∑ _k : Fin d, (2 * θ / d) :=
      sum_lt_sum (fun j _ => min_le_right _ _)
        ⟨k, mem_univ k, by rw [min_eq_left hk.le]; exact hk⟩
    linarith
  · intro h
    calc ∑ k, min (V0 k) (2 * θ / d) = ∑ _k : Fin d, (2 * θ / d) :=
          sum_congr rfl fun k _ => min_eq_right (h k)
      _ = 2 * θ := hc

/-- The paper's counterexample to "`tr V* = 2θ` always" (`Σ = diag(.05,.5,3)`, `A = .5 I`, `ρ=0`,
`Σ_z = I`; the record-only errors are `(.05,.5,3)`): `θ = .15` gives `tr V* = .25 < .30`. -/
theorem counterexample_015 :
    (∑ k : Fin 3, min (![(1/20 : ℝ), 1/2, 3] k) (2 * (15/100 : ℝ) / 3)) = 1/4 ∧
    (1/4 : ℝ) < 2 * (15/100) := by
  refine ⟨?_, by norm_num⟩
  simp [Fin.sum_univ_three]
  norm_num [min_def]

/-- `θ = .2`: `tr V* = .3167 < .40` (exactly `19/60`). -/
theorem counterexample_02 :
    (∑ k : Fin 3, min (![(1/20 : ℝ), 1/2, 3] k) (2 * (1/5 : ℝ) / 3)) = 19/60 ∧
    (19/60 : ℝ) < 2 * (1/5) := by
  refine ⟨?_, by norm_num⟩
  simp [Fin.sum_univ_three]
  norm_num [min_def]

/-! ### Matrix form of Theorem 6′: `V ≤ vI ⇒ tr V ≤ 2θ`; equality iff `V = vI` (interior case) -/

section Matrix
variable (V : Matrix (Fin d) (Fin d) ℝ) (v : ℝ)

/-- `tr V = d v − tr (vI − V)`. -/
lemma trace_eq : V.trace = d * v - ((v • (1 : Matrix (Fin d) (Fin d) ℝ)) - V).trace := by
  simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  ring

/-- Entry-stopping `V ≤ v I` (Loewner) ⇒ `tr V ≤ d v = 2θ`. -/
theorem trace_le (hV : ((v • (1 : Matrix (Fin d) (Fin d) ℝ)) - V).PosSemidef) :
    V.trace ≤ d * v := by
  have := hV.trace_nonneg
  rw [trace_eq V v]; linarith

/-- Interior case: if `V ≤ vI` and equality `tr V = d v` (equivalently equality on the whole
space), then `V = v I`: the error matrix is isotropic. -/
theorem eq_of_trace_eq (hV : ((v • (1 : Matrix (Fin d) (Fin d) ℝ)) - V).PosSemidef)
    (h : V.trace = d * v) : V = v • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h0 : ((v • (1 : Matrix (Fin d) (Fin d) ℝ)) - V).trace = 0 := by
    rw [trace_eq V v] at h; linarith
  have := (hV.trace_eq_zero_iff).1 h0
  exact (sub_eq_zero.1 this).symm

/-- Equality on the whole space (`e'Ve = v |e|²` ∀`e`) forces `V = vI`: "all directions active". -/
theorem interior_isotropic (hV : ((v • (1 : Matrix (Fin d) (Fin d) ℝ)) - V).PosSemidef)
    (hact : ∀ e : Fin d → ℝ, e ⬝ᵥ (V.mulVec e) = v * (e ⬝ᵥ e)) :
    V = v • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  apply eq_of_trace_eq V v hV
  have : ∀ k : Fin d, V k k = v := by
    intro k
    have := hact (Pi.single k 1)
    simpa [Matrix.mulVec_single, dotProduct_single] using this
  simp [Matrix.trace, this]

/-- Iff form: `tr V = d v ↔ V = v I` under entry stopping. -/
theorem trace_eq_iff (hV : ((v • (1 : Matrix (Fin d) (Fin d) ℝ)) - V).PosSemidef) :
    V.trace = d * v ↔ V = v • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine ⟨eq_of_trace_eq V v hV, fun h => ?_⟩
  rw [h]; simp [Matrix.trace_smul, Matrix.trace_one]; ring

end Matrix

end
end Fama.ThmJ.Law2Six
