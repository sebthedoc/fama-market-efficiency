import MV.TAllTwoPsi
import MV.TAllTwoLift

/-! T3_ALL.md, Step 1: the chain that ends at `v = τ_ε/τ_T`, for every `v ≥ 1`, and its continuity. -/

open Set Filter Topology

noncomputable section

namespace MVT2

/-- `P_{k+1}` from round `k`. -/
def nP (P q : ℝ) : ℝ := P/(1 - XX P q)

/-- `c` of a round. -/
def cR (P q : ℝ) : ℝ := 2*√(XX P q * P)/(1 + XX P q * nP P q)

/-- `p = (1-c) √((1-x)/x)`. -/
def pR (P q : ℝ) : ℝ := (1 - cR P q)*√((1 - XX P q)/XX P q)

/-- The input `(P_k, q_k)` of round `k`. -/
def st (γ v : ℝ) : ℕ → ℝ × ℝ
  | 0 => (v, 0)
  | k+1 => (nP (st γ v k).1 (st γ v k).2, (1-γ^(k+1))/γ * pR (st γ v k).1 (st γ v k).2)

/-- `√x (1-x) ψ = 1 - 2x + c`. -/
lemma psi_D {P x n : ℝ} (hx : 0 < x) (hx1 : x < 1) (hn : 0 < n) (e1 : n*(1-x) = P) :
    1 - 2*x + 2*√(x*P)/(1+x*n) = √x*(1-x)*psi P x := by
  have hs : 0 < 1-x := by linarith
  have hr : 0 < √x := Real.sqrt_pos.mpr hx
  have hr2 := Real.sq_sqrt hx.le
  have e2 : 1 + (P-1)*x = (1-x)*(1+x*n) := by linear_combination -x*e1
  have hd : 0 < 1+x*n := by positivity
  unfold psi
  rw [e2, Real.sqrt_mul hx.le]
  generalize √P = w
  have a1 : √x*(1-x)*(1/√x) = 1-x := by field_simp
  have a2 : √x*(1-x)*(√x/(1-x)) = x := by
    rw [show √x*(1-x)*(√x/(1-x)) = √x^2*((1-x)/(1-x)) by ring, hr2, div_self hs.ne', mul_one]
  have a3 : √x*(1-x)*(2*w/((1-x)*(1+x*n))) = 2*(√x*w)/(1+x*n) := by field_simp
  linear_combination -a1 + a2 - a3

/-- One round. -/
lemma round_facts {P q : ℝ} (hP : 1 ≤ P) (hq : 0 ≤ q) :
    0 < XX P q ∧ XX P q < 1 ∧ nP P q * (1 - XX P q) = P ∧ P ≤ nP P q ∧ 0 ≤ cR P q ∧ cR P q < 1 ∧
      0 < pR P q ∧ 1 - 2*XX P q + cR P q = √(XX P q) * (1 - XX P q) * q := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := XX_spec hP hq
  have hs : 0 < 1 - XX P q := by linarith
  have hP0 : 0 < P := by linarith
  have e1 : nP P q * (1 - XX P q) = P := by unfold nP; field_simp
  have hn : P ≤ nP P q := by unfold nP; rw [le_div_iff₀ hs]; nlinarith
  have hn0 : 0 < nP P q := by linarith
  have hc0 : 0 ≤ cR P q := by unfold cR; positivity
  have hc1 : cR P q < 1 := by
    unfold cR
    rw [div_lt_one (by positivity)]
    have a1 := Real.sq_sqrt (mul_pos h0 hP0).le
    have a2 : XX P q * P < XX P q * nP P q := by
      refine mul_lt_mul_of_pos_left ?_ h0
      unfold nP; rw [lt_div_iff₀ hs]; nlinarith
    nlinarith [sq_nonneg (√(XX P q * P) - 1)]
  refine ⟨h0, h1, e1, hn, hc0, hc1, ?_, ?_⟩
  · unfold pR; have : 0 < 1 - cR P q := by linarith
    positivity
  · have := psi_D h0 h1 hn0 e1
    rw [h2] at this
    exact this

/-- A round is small when `q` is large. -/
lemma round_small {P q : ℝ} (hP : 1 ≤ P) (hq : 0 ≤ q) : q^2 * XX P q < 4 := by
  obtain ⟨h0, h1, -, -, -, hc, -, hD⟩ := round_facts hP hq
  have hs : 0 < 1 - XX P q := by linarith
  have h2 : √(XX P q) * q < 2 := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h hs.le
    linarith
  have h3 : 0 ≤ √(XX P q) * q := by positivity
  calc q^2 * XX P q = (√(XX P q) * q)^2 := by rw [mul_pow, Real.sq_sqrt h0.le]; ring
    _ < 2^2 := pow_lt_pow_left₀ h2 h3 two_ne_zero
    _ = 4 := by norm_num

section chain
variable {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
include hγ0 hγ1

lemma st_good {v : ℝ} (hv : 1 ≤ v) (k : ℕ) : 1 ≤ (st γ v k).1 ∧ 0 ≤ (st γ v k).2 := by
  induction k with
  | zero => exact ⟨hv, le_rfl⟩
  | succ k ih =>
    obtain ⟨-, -, -, h, -, -, hp, -⟩ := round_facts ih.1 ih.2
    have : 0 ≤ 1-γ^(k+1) := sub_nonneg.mpr (pow_le_one₀ hγ0.le hγ1.le)
    exact ⟨ih.1.trans h, by unfold st; positivity⟩

lemma st_mono {v : ℝ} (hv : 1 ≤ v) : Monotone fun k => (st γ v k).1 :=
  monotone_nat_of_le_succ fun k => by
    have ih := st_good hγ0 hγ1 hv k
    exact (round_facts ih.1 ih.2).2.2.2.1

/-- The chain satisfies the equations. -/
lemma st_chain {v : ℝ} (hv : 1 ≤ v) :
    BChain γ (fun k => (st γ v k).1) (fun k => XX (st γ v k).1 (st γ v k).2) := by
  have F := fun k => round_facts (st_good hγ0 hγ1 hv k).1 (st_good hγ0 hγ1 hv k).2
  exact {
    hP := fun k => one_pos.trans_le (st_good hγ0 hγ1 hv k).1
    hx0 := fun k => (F k).1
    hx1 := fun k => (F k).2.1
    hS := fun k => (F k).2.2.1
    hc := fun k => (F k).2.2.2.2.2.1
    h0 := (F 0).2.2.2.2.2.2.2.trans (mul_zero _)
    hr := fun k => (F (k+1)).2.2.2.2.2.2.2 }

lemma st_cont (k : ℕ) : ContinuousOn (fun v => (st γ v k).1) (Ici 1) ∧
    ContinuousOn (fun v => (st γ v k).2) (Ici 1) := by
  induction k with
  | zero => exact ⟨continuousOn_id, continuousOn_const⟩
  | succ k ih =>
    obtain ⟨cP, cq⟩ := ih
    have G : ∀ v ∈ Ici (1:ℝ), 1 ≤ (st γ v k).1 ∧ 0 ≤ (st γ v k).2 := fun v hv => st_good hγ0 hγ1 hv k
    have F := fun v (hv : v ∈ Ici (1:ℝ)) => round_facts (G v hv).1 (G v hv).2
    have cX := XX_cont cP cq (fun v hv => (G v hv).1) (fun v hv => (G v hv).2)
    have cn : ContinuousOn (fun v => nP (st γ v k).1 (st γ v k).2) (Ici 1) := by
      unfold nP
      exact cP.div (continuousOn_const.sub cX) fun v hv => (sub_pos.mpr (F v hv).2.1).ne'
    have cc : ContinuousOn (fun v => cR (st γ v k).1 (st γ v k).2) (Ici 1) := by
      unfold cR
      refine (continuousOn_const.mul (cX.mul cP).sqrt).div (continuousOn_const.add (cX.mul cn))
        fun v hv => ?_
      have h1 := (F v hv).1
      have h2 : 0 < nP (st γ v k).1 (st γ v k).2 :=
        one_pos.trans_le ((G v hv).1.trans (F v hv).2.2.2.1)
      have := mul_pos h1 h2
      exact (by linarith : 0 < 1 + XX (st γ v k).1 (st γ v k).2 * nP (st γ v k).1 (st γ v k).2).ne'
    have cp : ContinuousOn (fun v => pR (st γ v k).1 (st γ v k).2) (Ici 1) := by
      unfold pR
      exact (continuousOn_const.sub cc).mul
        ((continuousOn_const.sub cX).div cX fun v hv => (F v hv).1.ne').sqrt
    exact ⟨cn, continuousOn_const.mul cp⟩

end chain
end MVT2
#print axioms MVT2.st_chain
#print axioms MVT2.st_cont
