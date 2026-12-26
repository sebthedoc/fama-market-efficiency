import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-!
Private values, step to equilibrium: under the changed measure the pair (S*, δ) has the drift matrix
[[-γS, -g y/2], [p y, 2ξ - m]] with ξ = p ψnn ≤ 0 (VERIFICATION.tex, Lemma 2). Every eigenvalue has a
negative real part.
-/
theorem KOWPrivate.growth {γS g p y ξ m : ℝ} (hS : 0 < γS) (hg : 0 < g) (hp : 0 < p) (hm : 0 < m)
    (hξ : ξ ≤ 0) (μ : ℂ)
    (h : (Matrix.det !![μ - ((-γS : ℝ) : ℂ), -((-(g*y/2) : ℝ) : ℂ); -((p*y : ℝ) : ℂ), μ - ((2*ξ-m : ℝ) : ℂ)]) = 0) :
    μ.re < 0 := by
  rw [Matrix.det_fin_two_of] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at h1 h2
  by_contra hc
  rw [not_lt] at hc
  have T : 0 < 2*μ.re + γS + m - 2*ξ := by linarith
  have him : μ.im = 0 := by
    have : μ.im*(2*μ.re + γS + m - 2*ξ) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right T.ne'
  rw [him] at h1
  have a : 0 < (μ.re+γS)*(μ.re+m-2*ξ) := mul_pos (by linarith) (by linarith)
  have b : 0 ≤ g*p*y^2/2 := by positivity
  nlinarith
#print axioms KOWPrivate.growth
