import AKV.Statement

/-!
Checks of the definitions. (1) The payoff of Statement.lean is (2.4) of the print. (2) One market in
which all hypotheses hold and two betas are above one, so that (3.3) and Theorem 3.4 do not apply;
and one Nash equilibrium of it.
-/

open Matrix
open scoped ENNReal

noncomputable section

namespace AKV
namespace Market

variable {I K : Type*} [Fintype I] [Fintype K] (M : Market I K)

lemma ip_comm (x y : K → ℝ) : M.ip x y = M.ip y x := by
  have h : M.Cᵀ = M.C := by
    have := M.C_pos.isHermitian; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  unfold ip
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

lemma ip_smul_left (c : ℝ) (x y : K → ℝ) : M.ip (c • x) y = c*M.ip x y := by
  unfold ip; rw [smul_dotProduct, smul_eq_mul]
lemma ip_sub_left (x y z : K → ℝ) : M.ip (x - y) z = M.ip x z - M.ip y z := by
  unfold ip; rw [sub_dotProduct]

/-- `|a_I|² > 0`. -/
lemma A_pos : 0 < M.ip M.aI M.aI := by
  have := M.C_pos.dotProduct_mulVec_pos M.aI_ne
  simpa [ip, aI] using this

/-- (2.4): the payoff in terms of the share `k` and of `u = 1/θ_I`. The term `|a_i|²/(2δ_i)` does not
depend on any choice; the print keeps it in `u_i`. -/
theorem V_eq (i : I) (y x : ℝ≥0∞) (h : y + x ≠ 0) :
    M.V i y x = M.ip (M.a i) (M.a i)/(2*M.δ i) + M.ip M.aI M.aI
      *(((y+x)⁻¹).toReal*(share y x - M.β i) - share y x^2/(2*M.δ i)) := by
  have hA := M.A_pos
  have hd := M.δ_pos i
  have hβ : M.ip M.aI (M.a i) = M.β i*M.ip M.aI M.aI := by unfold β; field_simp
  have hp : ∀ q : K → ℝ, M.price (y+x) ⬝ᵥ q = -(((y+x)⁻¹).toReal*M.ip q M.aI) := fun q => by
    unfold price ip; rw [neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  unfold V
  rw [ite_eq_right h]
  unfold util
  rw [hp]
  unfold alloc
  generalize share y x = k
  generalize ((y+x)⁻¹).toReal = u
  have e1 : M.ip (k • M.aI - M.a i) (M.a i) = k*(M.β i*M.ip M.aI M.aI) - M.ip (M.a i) (M.a i) := by
    rw [ip_sub_left, ip_smul_left, hβ]
  have e2 : M.ip (k • M.aI - M.a i) M.aI = k*M.ip M.aI M.aI - M.β i*M.ip M.aI M.aI := by
    rw [ip_sub_left, ip_smul_left, M.ip_comm (M.a i), hβ]
  have e3 : M.ip (k • M.aI - M.a i) (k • M.aI - M.a i) = k*(k*M.ip M.aI M.aI - M.β i*M.ip M.aI M.aI)
      - (k*(M.β i*M.ip M.aI M.aI) - M.ip (M.a i) (M.a i)) := by
    rw [M.ip_comm, ip_sub_left, ip_smul_left, M.ip_comm M.aI, e2, M.ip_comm (M.a i) (_ - _), e1]
  rw [e1, e2, e3]
  field_simp
  ring

/-- One security, three traders, `a = (3, 2, -4)`, all risk tolerances 1. -/
def ex : Market (Fin 3) (Fin 1) where
  C := 1
  C_pos := Matrix.PosDef.one
  a := ![fun _ => 3, fun _ => 2, fun _ => -4]
  δ := fun _ => 1
  δ_pos := fun _ => one_pos
  aI_ne := by
    intro h
    have := congrFun h 0
    norm_num [Fin.sum_univ_three] at this

lemma ex_aI : ex.aI = fun _ => 1 := by
  funext j; simp [aI, ex, Fin.sum_univ_three]; norm_num

/-- The betas are 3, 2, -4: two of them are above one, so (3.3) fails. -/
lemma ex_β : ex.β 0 = 3 ∧ ex.β 1 = 2 ∧ ex.β 2 = -4 := by
  unfold β
  rw [ex_aI]
  simp [ip, ex, dotProduct]

lemma ex_A : ex.ip ex.aI ex.aI = 1 := by rw [ex_aI]; simp [ip, ex, dotProduct]

/-- Against a finite `x > 0`: a share `k` that satisfies the first-order condition, or `k = 0` for
`β ≤ -1`, is a best choice. Written for the example (`δ = 1`, `|a_I| = 1`). -/
lemma ex_max (i : Fin 3) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : (x+2)*(y/(y+x)) = 1 + ex.β i ∨ (y = 0 ∧ ex.β i ≤ -1)) :
    ex.IsMax i (ENNReal.ofReal x) (ENNReal.ofReal y) := by
  have fin : ∀ v : ℝ, 0 ≤ v → ex.V i (ENNReal.ofReal v) (ENNReal.ofReal x)
      = ex.ip (ex.a i) (ex.a i)/2 + ((1 - v/(v+x))/x*(v/(v+x) - ex.β i) - (v/(v+x))^2/2) := by
    intro v hv
    have hp : 0 < v+x := by linarith
    have e : ENNReal.ofReal v + ENNReal.ofReal x = ENNReal.ofReal (v+x) :=
      (ENNReal.ofReal_add hv hx.le).symm
    have s : share (ENNReal.ofReal v) (ENNReal.ofReal x) = v/(v+x) := by
      unfold share
      rw [ite_eq_right ENNReal.ofReal_ne_top, e, ← ENNReal.ofReal_div_of_pos hp,
        ENNReal.toReal_ofReal (by positivity)]
    rw [ex.V_eq i _ _ (by rw [e]; simpa using hp), s, ex_A, e, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp.le]
    change _/(2*1) + 1*(_ - _/(2*1)) = _
    field_simp; ring
  have top : ex.V i ⊤ (ENNReal.ofReal x) = ex.ip (ex.a i) (ex.a i)/2
      + ((1-1)/x*(1 - ex.β i) - 1^2/2) := by
    rw [ex.V_eq i _ _ (by simp), ex_A]
    change _/(2*1) + 1*(_ - _/(2*1)) = _
    simp [share]
  -- the quadratic in `k`
  have quad : ∀ k : ℝ, 0 ≤ k → (1-k)/x*(k - ex.β i) - k^2/2
      ≤ (1 - y/(y+x))/x*(y/(y+x) - ex.β i) - (y/(y+x))^2/2 := by
    intro k hk
    have e : ∀ m : ℝ, (1-m)/x*(m - ex.β i) - m^2/2
        = (-(x+2)*m^2 + 2*(1+ex.β i)*m - 2*ex.β i)/(2*x) := fun m => by field_simp; ring
    rw [e, e, div_le_div_iff_of_pos_right (by positivity)]
    rcases h with h | ⟨h, hβ⟩
    · generalize y/(y+x) = m at h ⊢
      rw [← h]
      have := mul_nonneg (by linarith : 0 ≤ x+2) (sq_nonneg (k-m))
      linarith
    · rw [h, zero_div]
      have h1 := mul_nonneg (by linarith : 0 ≤ x+2) (sq_nonneg k)
      have h2 := mul_nonneg (by linarith : 0 ≤ -(1+ex.β i)) hk
      linarith
  intro z
  rw [fin y hy]
  induction z using ENNReal.recTopCoe with
  | top => rw [top]; have := quad 1 zero_le_one; linarith
  | coe v =>
    have := fin v v.2
    rw [ENNReal.ofReal_coe_nnreal] at this
    rw [this]
    have := quad ((v:ℝ)/(v+x)) (by have := v.2; positivity)
    linarith

/-- `θ = (10, 10/3, 0)` is a Nash equilibrium of it. -/
theorem ex_nash : ex.IsNash ![ENNReal.ofReal 10, ENNReal.ofReal (10/3), ENNReal.ofReal 0] := by
  obtain ⟨b0, b1, b2⟩ := ex_β
  have br : ∀ (i : Fin 3) {x : ℝ} {y : ℝ≥0∞}, ex.IsMax i (ENNReal.ofReal x) y →
      ex.IsBR i (ENNReal.ofReal x) y := fun i x y h => by
    unfold IsBR; rw [ite_eq_right ENNReal.ofReal_ne_top]; exact h
  have t : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → ENNReal.ofReal u + ENNReal.ofReal v = ENNReal.ofReal (u+v) :=
    fun u v hu hv => (ENNReal.ofReal_add hu hv).symm
  refine ⟨?_, fun i => ?_⟩
  · rw [Fin.sum_univ_three]
    exact lt_of_lt_of_le (by simp : 0 < ENNReal.ofReal 10) (by
      rw [add_assoc]; exact le_self_add)
  · fin_cases i
    · have e : ∑ j ∈ Finset.univ.erase (0 : Fin 3),
          (![ENNReal.ofReal 10, ENNReal.ofReal (10/3), ENNReal.ofReal 0] : Fin 3 → ℝ≥0∞) j
          = ENNReal.ofReal (10/3) := by
        rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
        simp
      have := br 0 (ex_max 0 (x := 10/3) (y := 10) (by norm_num) (by norm_num)
        (Or.inl (by rw [b0]; norm_num)))
      rw [← e] at this; exact this
    · have e : ∑ j ∈ Finset.univ.erase (1 : Fin 3),
          (![ENNReal.ofReal 10, ENNReal.ofReal (10/3), ENNReal.ofReal 0] : Fin 3 → ℝ≥0∞) j
          = ENNReal.ofReal 10 := by
        rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.sum_pair (by decide)]
        simp
      have := br 1 (ex_max 1 (x := 10) (y := 10/3) (by norm_num) (by norm_num)
        (Or.inl (by rw [b1]; norm_num)))
      rw [← e] at this; exact this
    · have e : ∑ j ∈ Finset.univ.erase (2 : Fin 3),
          (![ENNReal.ofReal 10, ENNReal.ofReal (10/3), ENNReal.ofReal 0] : Fin 3 → ℝ≥0∞) j
          = ENNReal.ofReal (40/3) := by
        rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide)]
        change ENNReal.ofReal 10 + ENNReal.ofReal (10/3) = _
        rw [t _ _ (by norm_num) (by norm_num)]; norm_num
      have := br 2 (ex_max 2 (x := 40/3) (y := 0) (by norm_num) le_rfl
        (Or.inr ⟨rfl, by rw [b2]; norm_num⟩))
      rw [← e] at this; exact this

end Market
end AKV
#print axioms AKV.Market.V_eq
#print axioms AKV.Market.ex_β
#print axioms AKV.Market.ex_nash
