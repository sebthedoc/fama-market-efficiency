import Fama.ThmJ.Base
import Fama.ThmJ.Equilibrium
import Fama.ThmJ.Limit

/-!
# Theorem J, Lemma 3 derived from the insider's first-order conditions

Namespace `Fama.ThmJ.Lemma3`.

Insider `i`'s ergodic profit against rivals (aggregate slope fixed) is
`P(b,t) = (b - b²/(2t)) * S/(2(a'_i + λ b)) - k t`, `S = Σ + λ² σ_z²`,
`a'_i = a + λ Σ_{j≠i} β_j`.  The common state variance at a profile is
`V = S/(2 (a'_i + λ β_i)) = S/(2(a+q))` with `q = λ Σ_j β_j`; it is the SAME for all insiders.
-/
namespace Fama.ThmJ.Lemma3

open Set Fama.ThmJ

noncomputable section

/-- Insider's ergodic profit as a function of its own slope `b` and capacity `t`;
`a'` = `a + (N-1)λβ` (rivals' part), `S = Σ + λ² σ_z²`. -/
def P (S k lam a' b t : ℝ) : ℝ := (b - b ^ 2 / (2 * t)) * (S / (2 * (a' + lam * b))) - k * t

/-- ∂P/∂t at `(b,t)`: `b² V / (2t²) - k`, `V = S/(2(a'+λb))`. -/
theorem hasDerivAt_t {S k lam a' b t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => P S k lam a' b s)
      (b ^ 2 * (S / (2 * (a' + lam * b))) / (2 * t ^ 2) - k) t := by
  have h1 : HasDerivAt (fun s : ℝ => b ^ 2 / (2 * s)) (-(b ^ 2 * 2) / (2 * t) ^ 2) t := by
    have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact ((hasDerivAt_const t (b ^ 2)).div h2 (by positivity)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ => (b - b ^ 2 / (2 * s)) * (S / (2 * (a' + lam * b))) - k * s)
      (((0 - (-(b ^ 2 * 2) / (2 * t) ^ 2)) * (S / (2 * (a' + lam * b)))) - k * 1) t :=
    ((((hasDerivAt_const t b).sub h1).mul_const _).sub ((hasDerivAt_id t).const_mul k))
  unfold P
  refine h3.congr_deriv ?_
  field_simp
  ring

/-- ∂P/∂b at `(b,t)`. -/
theorem hasDerivAt_b {S k lam a' b t : ℝ} (ht : 0 < t) (hd : 0 < a' + lam * b) :
    HasDerivAt (fun x => P S k lam a' x t)
      ((1 - b / t) * (S / (2 * (a' + lam * b)))
        - (b - b ^ 2 / (2 * t)) * (S * lam / (2 * (a' + lam * b) ^ 2))) b := by
  have hg : HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * t)) (1 - 2 * b / (2 * t)) b := by
    have := (hasDerivAt_id' b).sub (((hasDerivAt_pow 2 b)).div_const (2 * t))
    convert this using 1
    simp
  have hden : HasDerivAt (fun x : ℝ => 2 * (a' + lam * x)) (2 * lam) b := by
    have := ((hasDerivAt_id b).const_mul lam |>.const_add a').const_mul 2
    simpa using this
  have hm : HasDerivAt (fun x : ℝ => S / (2 * (a' + lam * x)))
      ((0 * (2 * (a' + lam * b)) - S * (2 * lam)) / (2 * (a' + lam * b)) ^ 2) b :=
    (hasDerivAt_const b S).div hden (by positivity)
  have h3 := (hg.mul hm).sub_const (k * t)
  unfold P
  convert h3 using 1
  field_simp
  ring

/-- **Lemma 3, step 1 (β-FOC ⇒ best response).**  If `∂P/∂b = 0` at `(β,T)` with `S>0`,
`T>0`, `a'+λβ>0`, then `λβ² + 2a'β − 2a'T = 0`. -/
theorem foc_b {S k lam a' b t : ℝ} (hS : 0 < S) (ht : 0 < t) (hd : 0 < a' + lam * b)
    (h : deriv (fun x => P S k lam a' x t) b = 0) :
    lam * b ^ 2 + 2 * a' * b - 2 * a' * t = 0 := by
  rw [(hasDerivAt_b (S := S) (k := k) ht hd).deriv] at h
  have hm : 0 < S / (2 * (a' + lam * b)) := by positivity
  have key : (1 - b / t) * (a' + lam * b) - (b - b ^ 2 / (2 * t)) * lam = 0 := by
    have e : (1 - b / t) * (S / (2 * (a' + lam * b)))
        - (b - b ^ 2 / (2 * t)) * (S * lam / (2 * (a' + lam * b) ^ 2))
        = (S / (2 * (a' + lam * b))) *
          (((1 - b / t) * (a' + lam * b) - (b - b ^ 2 / (2 * t)) * lam) / (a' + lam * b)) := by
      field_simp
    rw [e] at h
    rcases mul_eq_zero.1 h with h0 | h0
    · exact absurd h0 hm.ne'
    · rcases div_eq_zero_iff.1 h0 with h1 | h1
      · exact h1
      · exact absurd h1 hd.ne'
  field_simp at key
  nlinarith [key]

/-- **Lemma 3, step 2 (T-FOC ⇒ capacity).**  If `∂P/∂t = 0` then `b² V = 2 k t²` with
`V = S/(2(a'+λb))`. -/
theorem foc_t {S k lam a' b t : ℝ} (ht : 0 < t)
    (h : deriv (fun s => P S k lam a' b s) t = 0) :
    b ^ 2 * (S / (2 * (a' + lam * b))) = 2 * k * t ^ 2 := by
  rw [(hasDerivAt_t (S := S) (k := k) (lam := lam) (a' := a') (b := b) ht).deriv] at h
  have h' : b ^ 2 * (S / (2 * (a' + lam * b))) / (2 * t ^ 2) = k := by linarith
  rw [div_eq_iff (by positivity)] at h'
  linarith

/-- **Lemma 3.**  At an interior stationary point of `P` (both FOCs, `b>0`, `t>0`) with state
variance `V := S/(2(a'+λb))` satisfying `V > 2k`: `t = b·√(V/2k)` and `u := √(V/2k) > 1`. -/
theorem lemma3 {S k lam a' b t : ℝ} (hk : 0 < k) (hb : 0 < b) (ht : 0 < t)
    {V : ℝ} (hV : V = S / (2 * (a' + lam * b))) (hV2 : 2 * k < V)
    (h : deriv (fun s => P S k lam a' b s) t = 0) :
    t = b * Real.sqrt (V / (2 * k)) ∧ 1 < Real.sqrt (V / (2 * k)) := by
  have h1 := foc_t ht h
  rw [← hV] at h1
  have hu : 1 < Real.sqrt (V / (2 * k)) := by
    rw [Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ (by linarith)]; linarith
  refine ⟨?_, hu⟩
  have hsq : Real.sqrt (V / (2 * k)) ^ 2 = V / (2 * k) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hpos : 0 < b * Real.sqrt (V / (2 * k)) := mul_pos hb (by linarith)
  have : t ^ 2 = (b * Real.sqrt (V / (2 * k))) ^ 2 := by
    rw [mul_pow, hsq]; field_simp; linarith
  exact (pow_left_inj₀ ht.le hpos.le two_ne_zero).1 this

/-- Joint best response ⇒ the FOC in `b` (slice). -/
theorem deriv_b_of_isLocalMax {S k lam a' b t : ℝ}
    (h : IsLocalMax (fun x => P S k lam a' x t) b) :
    deriv (fun x => P S k lam a' x t) b = 0 := h.deriv_eq_zero

/-- Joint best response ⇒ the FOC in `t` (slice). -/
theorem deriv_t_of_isLocalMax {S k lam a' b t : ℝ}
    (h : IsLocalMax (fun s => P S k lam a' b s) t) :
    deriv (fun s => P S k lam a' b s) t = 0 := h.deriv_eq_zero

/-- **Theorem E1' without the hypothesis `T_i = uβ_i`.**  Insiders `i : ι` (identical `k`) face a
common state variance `V = S/(2(a+q))` with `q = λ Σ_j β_j`, so that `a'_i = a+q-λβ_i` and
`a'_i + λβ_i = a+q` for all `i` (this is where `V` is the common equilibrium `Var(e)`).
If every insider's two FOCs hold at an interior point (`β_i>0`, `T_i>0`), `V>2k`, then
all `β_i`, `T_i`, `λβ_i` coincide. -/
theorem E1prime_foc {ι : Type*} (a q lam S k : ℝ) (ha : 0 < a) (hq : 0 ≤ q) (hlam : 0 < lam)
    (hS : 0 < S) (hk : 0 < k) (hV : 2 * k < S / (2 * (a + q)))
    (β T : ι → ℝ) (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 < T i)
    (hpos : ∀ i, 0 < a + q - lam * β i)
    (hFb : ∀ i, deriv (fun x => P S k lam (a + q - lam * β i) x (T i)) (β i) = 0)
    (hFt : ∀ i, deriv (fun s => P S k lam (a + q - lam * β i) (β i) s) (T i) = 0) :
    ∀ i j, β i = β j ∧ T i = T j ∧ lam * β i = lam * β j := by
  have hsum : ∀ i, (a + q - lam * β i) + lam * β i = a + q := fun i => by ring
  have hd : ∀ i, 0 < (a + q - lam * β i) + lam * β i := fun i => by
    rw [hsum]; linarith [hpos i, mul_pos hlam (hβ i)]
  have hVi : ∀ i, S / (2 * (a + q)) = S / (2 * ((a + q - lam * β i) + lam * β i)) :=
    fun i => by rw [hsum]
  have hL3 : ∀ i, T i = β i * Real.sqrt (S / (2 * (a + q)) / (2 * k)) := fun i =>
    (lemma3 hk (hβ i) (hT i) (hVi i) hV (hFt i)).1
  refine Fama.ThmJ.Limit.E1_prime_symmetric a q lam (Real.sqrt (S / (2 * (a + q)) / (2 * k)))
    ha hq hlam β T hβ hpos (fun i => by rw [hL3 i]; ring) (fun i => ?_)
  have hb := foc_b hS (hT i) (hd i) (hFb i)
  have hp := hpos i
  have hA : (2 * (a + q - lam * β i)) ≠ 0 := by positivity
  have e : lam * β i ^ 2 / (2 * (a + q - lam * β i)) = T i - β i := by
    rw [div_eq_iff hA]; linarith
  linarith

end

end Fama.ThmJ.Lemma3
