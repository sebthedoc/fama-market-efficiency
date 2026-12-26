import KV.Statement

/-!
# Uniqueness: what is to be proved

Definitions only. `IsSolution` is the one of `Statement.lean`: the equations (26), (27) and the
boundary conditions of the print, nothing more.
-/

open Filter Topology Set

namespace KV

/-- Any two solutions agree on `(0, ∞)`, for all parameters. -/
def UniqueStatement : Prop :=
  ∀ p : Params, ∀ q₁ F₁ q₂ F₂ : ℝ → ℝ, p.IsSolution q₁ F₁ → p.IsSolution q₂ F₂ →
    EqOn q₁ q₂ (Ioi 0) ∧ EqOn F₁ F₂ (Ioi 0)

/-- For all parameters a solution exists, any other agrees with it on `(0, ∞)`, and every solution
has all the properties: monotonicity, the printed limits, the limits of `F'(w) w` and `F''(w) w²`,
and `F' > 0`. -/
def ExactlyOneStatement : Prop :=
  ∀ p : Params,
    (∃ q F : ℝ → ℝ, p.IsSolution q F ∧ ∀ q' F' : ℝ → ℝ, p.IsSolution q' F' →
      EqOn q' q (Ioi 0) ∧ EqOn F' F (Ioi 0)) ∧
    ∀ q F : ℝ → ℝ, p.IsSolution q F →
      p.Monotone' q ∧ p.Limits q F ∧ Params.DerivLimits F ∧ ∀ w, 0 < w → 0 < deriv F w

/-- A solution with SHORT-LIVED hedgers: equation (26) with `F = 0`, and positive limits of `A(w) w`
at zero and of `q` at infinity, as in the first part of the printed Theorem 1. Existence is the
authors' theorem. -/
structure Params.IsShortSolution (p : Params) (q : ℝ → ℝ) : Prop where
  q_pos : ∀ w, 0 < w → 0 < q w
  q_smooth : ContDiffOn ℝ 2 q (Ioi 0)
  den_ne : ∀ w, 0 < w → p.α + p.A q w ≠ 0
  eq26 : ∀ w, 0 < w → p.Eq26 q (fun _ => 0) w
  A_zero : ∃ a, 0 < a ∧ Tendsto (fun w => p.A q w * w) (𝓝[>] 0) (𝓝 a)
  q_top : ∃ b, 0 < b ∧ Tendsto q atTop (𝓝 b)

/-- Any two solutions with short-lived hedgers agree on `(0, ∞)`, for all parameters. -/
def ShortUniqueStatement : Prop :=
  ∀ p : Params, ∀ q₁ q₂ : ℝ → ℝ, p.IsShortSolution q₁ → p.IsShortSolution q₂ → EqOn q₁ q₂ (Ioi 0)

end KV
