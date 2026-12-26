import Mathlib

/-! T3_ALL.md, Step 1: one round backwards. `psi P` is strictly decreasing, its root `XX P q` is unique
and continuous. -/

open Set Filter Topology

noncomputable section

namespace MVT2

/-- `ψ(x; P)` of T3_ALL.md. -/
def psi (P x : ℝ) : ℝ := 1/√x - √x/(1-x) + 2*√P/(1+(P-1)*x)

lemma psi_anti {P x y : ℝ} (hP : 1 ≤ P) (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    psi P y < psi P x := by
  have h1 : √x < √y := Real.sqrt_lt_sqrt hx.le hxy
  have h0 : 0 < √x := Real.sqrt_pos.mpr hx
  have h2 : 1/√y < 1/√x := one_div_lt_one_div_of_lt h0 h1
  have h3 : √x/(1-x) ≤ √y/(1-y) :=
    div_le_div₀ (Real.sqrt_nonneg _) h1.le (by linarith) (by linarith)
  have hP' : 0 ≤ P-1 := by linarith
  have h4 : 2*√P/(1+(P-1)*y) ≤ 2*√P/(1+(P-1)*x) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hxy.le hP'])
  unfold psi; linarith

lemma psi_lt_iff {P x y : ℝ} (hP : 1 ≤ P) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    psi P y < psi P x ↔ x < y := by
  refine ⟨fun h => ?_, fun h => psi_anti hP hx.1 h hy.2⟩
  by_contra hc
  rcases (not_lt.mp hc).lt_or_eq with h' | h'
  · exact lt_asymm h (psi_anti hP hy.1 h' hx.2)
  · subst h'; exact lt_irrefl _ h

lemma psi_cont {P : ℝ} (hP : 1 ≤ P) : ContinuousOn (psi P) (Ioo 0 1) := by
  have hP' : 0 ≤ P-1 := by linarith
  have h1 : ContinuousOn (fun x : ℝ => √x) (Ioo 0 1) := Real.continuous_sqrt.continuousOn
  have h2 : ContinuousOn (fun x : ℝ => 1 - x) (Ioo 0 1) := by fun_prop
  have h3 : ContinuousOn (fun x : ℝ => 1 + (P-1)*x) (Ioo 0 1) := by fun_prop
  have a1 : ContinuousOn (fun x : ℝ => 1/√x) (Ioo 0 1) :=
    continuousOn_const.div h1 fun x hx => (Real.sqrt_pos.mpr hx.1).ne'
  have a2 : ContinuousOn (fun x : ℝ => √x/(1-x)) (Ioo 0 1) :=
    h1.div h2 fun x hx => (sub_pos.mpr hx.2).ne'
  have a3 : ContinuousOn (fun x : ℝ => 2*√P/(1+(P-1)*x)) (Ioo 0 1) :=
    continuousOn_const.div h3 fun x hx => by
      have := mul_nonneg hP' hx.1.le
      exact (by linarith : 0 < 1+(P-1)*x).ne'
  exact (a1.sub a2).add a3

lemma psi_exists {P q : ℝ} (hP : 1 ≤ P) (hq : 0 ≤ q) : ∃ x ∈ Ioo (0:ℝ) 1, psi P x = q := by
  have hP' : 0 ≤ P-1 := by linarith
  set a : ℝ := (1/(q+2))^2 with ha
  have hr : 0 < 1/(q+2) := by positivity
  have hr2 : 1/(q+2) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsa : √a = 1/(q+2) := Real.sqrt_sq hr.le
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1/4 := by rw [ha]; nlinarith
  have h1 : q ≤ psi P a := by
    have e1 : 1/√a = q+2 := by rw [hsa]; field_simp
    have e2 : √a/(1-a) ≤ 1 := by rw [div_le_one (by linarith), hsa]; linarith
    have e3 : 0 ≤ 2*√P/(1+(P-1)*a) := by positivity
    unfold psi; linarith
  have h2 : psi P (9/10) ≤ q := by
    have s1 : (9/10:ℝ) ≤ √(9/10) := Real.le_sqrt_of_sq_le (by norm_num)
    have e1 : 1/√(9/10:ℝ) ≤ 1/(9/10) := one_div_le_one_div_of_le (by norm_num) s1
    have e2 : (9:ℝ) ≤ √(9/10)/(1-9/10) := by rw [le_div_iff₀ (by norm_num)]; linarith
    have e3 : 2*√P/(1+(P-1)*(9/10)) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ P by linarith), sq_nonneg (√P-1)]
    unfold psi
    norm_num at e1 e2 e3 ⊢
    linarith
  obtain ⟨x, hx, hxe⟩ := isPreconnected_Ioo.intermediate_value (s := Ioo (0:ℝ) 1)
    (show (9/10:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
    (show a ∈ Ioo (0:ℝ) 1 from ⟨ha0, by linarith⟩) (psi_cont hP) ⟨h2, h1⟩
  exact ⟨x, hx, hxe⟩

open Classical in
/-- The root of `ψ(x; P) = q`. -/
def XX (P q : ℝ) : ℝ := if h : ∃ x ∈ Ioo (0:ℝ) 1, psi P x = q then h.choose else 1/2

lemma XX_spec {P q : ℝ} (hP : 1 ≤ P) (hq : 0 ≤ q) : XX P q ∈ Ioo (0:ℝ) 1 ∧ psi P (XX P q) = q := by
  have h := psi_exists hP hq
  unfold XX; rw [dite_eq_left h]; exact h.choose_spec

lemma XX_eq {P q x : ℝ} (hP : 1 ≤ P) (hq : 0 ≤ q) (hx : x ∈ Ioo (0:ℝ) 1) (h : psi P x = q) :
    XX P q = x := by
  obtain ⟨h1, h2⟩ := XX_spec hP hq
  rcases lt_trichotomy (XX P q) x with h' | h' | h'
  · have := psi_anti hP h1.1 h' hx.2; linarith
  · exact h'
  · have := psi_anti hP hx.1 h' h1.2; linarith

lemma lt_XX {P q x : ℝ} (hP : 1 ≤ P) (hq : 0 ≤ q) (hx : x ∈ Ioo (0:ℝ) 1) :
    x < XX P q ↔ q < psi P x := by
  obtain ⟨h1, h2⟩ := XX_spec hP hq
  rw [← psi_lt_iff hP hx h1, h2]

lemma XX_lt {P q x : ℝ} (hP : 1 ≤ P) (hq : 0 ≤ q) (hx : x ∈ Ioo (0:ℝ) 1) :
    XX P q < x ↔ psi P x < q := by
  obtain ⟨h1, h2⟩ := XX_spec hP hq
  rw [← psi_lt_iff hP h1 hx, h2]

/-- The root moves continuously. -/
lemma XX_cont {S : Set ℝ} {P q : ℝ → ℝ} (hP : ContinuousOn P S) (hq : ContinuousOn q S)
    (hP1 : ∀ v ∈ S, 1 ≤ P v) (hq0 : ∀ v ∈ S, 0 ≤ q v) :
    ContinuousOn (fun v => XX (P v) (q v)) S := by
  have key : ∀ y ∈ Ioo (0:ℝ) 1, ContinuousOn (fun v => psi (P v) y) S := by
    intro y hy
    unfold psi
    refine continuousOn_const.add ((continuousOn_const.mul
      (Real.continuous_sqrt.comp_continuousOn hP)).div
      (continuousOn_const.add ((hP.sub continuousOn_const).mul continuousOn_const)) ?_)
    intro v hv
    have := mul_nonneg (sub_nonneg.mpr (hP1 v hv)) hy.1.le
    exact (by linarith : 0 < 1+(P v-1)*y).ne'
  intro v hv
  obtain ⟨hX, -⟩ := XX_spec (hP1 v hv) (hq0 v hv)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt ha hX.1)
    have hy : y ∈ Ioo (0:ℝ) 1 := ⟨(le_max_right _ _).trans_lt hy1, hy2.trans hX.2⟩
    have h1 := (lt_XX (hP1 v hv) (hq0 v hv) hy).mp hy2
    filter_upwards [(hq v hv).eventually_lt (key y hy v hv) h1, self_mem_nhdsWithin] with w hw hwS
    exact ((le_max_left _ _).trans_lt hy1).trans ((lt_XX (hP1 w hwS) (hq0 w hwS) hy).mpr hw)
  · obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hb hX.2)
    have hy : y ∈ Ioo (0:ℝ) 1 := ⟨hX.1.trans hy1, hy2.trans_le (min_le_right _ _)⟩
    have h1 := (XX_lt (hP1 v hv) (hq0 v hv) hy).mp hy1
    filter_upwards [(key y hy v hv).eventually_lt (hq v hv) h1, self_mem_nhdsWithin] with w hw hwS
    exact ((XX_lt (hP1 w hwS) (hq0 w hwS) hy).mpr hw).trans (hy2.trans_le (min_le_left _ _))

end MVT2
#print axioms MVT2.XX_cont
