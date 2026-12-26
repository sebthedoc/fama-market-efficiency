import Mathlib

/-!
PROOF.md, Steps 1 and 2, in real numbers. `B i` is `(1 + β_i)⁺`, `d i` the risk tolerance,
`s i = θ_i/θ_I`, `T = θ_I`.
-/

namespace AKV

variable {I : Type*} [Fintype I]

/-- (3.5) for all traders: a non-extreme equilibrium in shares. -/
structure Sys (d B : I → ℝ) (s : I → ℝ) (T : ℝ) : Prop where
  T_pos : 0 < T
  nonneg : ∀ i, 0 ≤ s i
  lt_one : ∀ i, s i < 1
  eq : ∀ i, d i*B i = 2*d i*s i + T*(s i*(1 - s i))
  sum : ∑ i, s i = 1

/-- (3.6): trader `k` can act as risk neutral. -/
def Ext [DecidableEq I] (d B : I → ℝ) (k : I) : Prop :=
  ∑ i ∈ Finset.univ.erase k, d i*B i ≤ d k*(B k - 2)

/-- `x(1-x)/(1-x-y)`. -/
noncomputable def G (x y : ℝ) : ℝ := x*(1-x)/(1-x-y)

lemma G_add {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : x+u+(y+v) < 1) : G x y + G u v ≤ G (x+u) (y+v) := by
  have e : ∀ a b : ℝ, a+b < 1 → G a b = a + a*b/(1-a-b) := fun a b hab => by
    have : 0 < 1-a-b := by linarith
    unfold G; field_simp; ring
  rw [e x y (by linarith), e u v (by linarith), e (x+u) (y+v) h]
  have hD : 0 < 1-(x+u)-(y+v) := by linarith
  have h1 : x*y/(1-x-y) ≤ x*y/(1-(x+u)-(y+v)) :=
    div_le_div_of_nonneg_left (by positivity) hD (by linarith)
  have h2 : u*v/(1-u-v) ≤ u*v/(1-(x+u)-(y+v)) :=
    div_le_div_of_nonneg_left (by positivity) hD (by linarith)
  have h3 : (x+u)*(y+v)/(1-(x+u)-(y+v)) = x*y/(1-(x+u)-(y+v)) + u*v/(1-(x+u)-(y+v))
      + (x*v+u*y)/(1-(x+u)-(y+v)) := by rw [← add_div, ← add_div]; ring_nf
  have h4 : 0 ≤ (x*v+u*y)/(1-(x+u)-(y+v)) := by positivity
  linarith

omit [Fintype I] in
/-- `G` is superadditive. -/
lemma G_sum (S : Finset I) (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∑ i ∈ S, x i + ∑ i ∈ S, y i < 1) :
    ∑ i ∈ S, G (x i) (y i) ≤ G (∑ i ∈ S, x i) (∑ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [G]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha] at h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := ih (by linarith [hx a, hy a])
    have h2 := G_add (hx a) (hy a) (Finset.sum_nonneg fun i (_ : i ∈ S) => hx i)
      (Finset.sum_nonneg fun i (_ : i ∈ S) => hy i) h
    linarith

section
variable [DecidableEq I] {d B : I → ℝ} {s s' : I → ℝ} {T T' : ℝ}

lemma sum_split (f : I → ℝ) (k : I) : ∑ i, f i = f k + ∑ i ∈ Finset.univ.erase k, f i :=
  (Finset.add_sum_erase _ f (Finset.mem_univ k)).symm

/-- Step 1, the main case. -/
lemma step1_lt (hd : ∀ i, 0 < d i) (h : Sys d B s T) (h' : Sys d B s' T') : ¬ T' < T := by
  intro hT
  have key : ∀ i, (s' i - s i)*(2*d i + T'*(1 - s i - s' i)) = (T-T')*(s i*(1-s i)) := fun i => by
    linear_combination h.eq i - h'.eq i
  have hT' := h'.T_pos
  have sD : ∑ i, (s' i - s i) = 0 := by rw [Finset.sum_sub_distrib, h.sum, h'.sum]; ring
  -- some share falls
  obtain ⟨k, hk⟩ : ∃ k, s' k < s k := by
    by_contra hc
    push Not at hc
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hc i)).mp sD
    have hz : ∀ i, s i = 0 := fun i => by
      have h1 := key i
      rw [h0 i (Finset.mem_univ i), zero_mul] at h1
      have h2 := (mul_eq_zero.mp h1.symm).resolve_left (by linarith)
      exact (mul_eq_zero.mp h2).resolve_right (by linarith [h.lt_one i])
    have := h.sum
    simp [hz] at this
  have sk : 0 < s k := (h'.nonneg k).trans_lt hk
  have sk1 : 0 < 1 - s k := by linarith [h.lt_one k]
  have rk : 0 < (T-T')*(s k*(1-s k)) := mul_pos (by linarith) (mul_pos sk sk1)
  have bk : 2*d k + T'*(1 - s k - s' k) < 0 := by
    rw [← key k] at rk
    exact neg_of_mul_pos_right rk (by linarith)
  have big : 0 < s k + s' k - 1 := by
    have : T'*(1 - s k - s' k) < T'*0 := by linarith [hd k]
    linarith [lt_of_mul_lt_mul_left this hT'.le]
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i ∈ Finset.univ.erase k, s i := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = ∑ i ∈ Finset.univ.erase k, s' i := ⟨_, rfl⟩
  have eA : s k = 1 - A := by have := sum_split s k; rw [h.sum, ← hA] at this; linarith
  have eA' : s' k = 1 - A' := by have := sum_split s' k; rw [h'.sum, ← hA'] at this; linarith
  have hAA : A + A' < 1 := by linarith
  -- the others
  have up : ∀ j ∈ Finset.univ.erase k, T'*(s' j - s j) ≤ (T-T')*G (s j) (s' j) := by
    intro j hj
    have l1 : s j ≤ A := hA ▸ Finset.single_le_sum (fun i _ => h.nonneg i) hj
    have l2 : s' j ≤ A' := hA' ▸ Finset.single_le_sum (fun i _ => h'.nonneg i) hj
    have hp : 0 < 1 - s j - s' j := by linarith
    have r0 : 0 ≤ (T-T')*(s j*(1-s j)) :=
      mul_nonneg (by linarith) (mul_nonneg (h.nonneg j) (by linarith [h.lt_one j]))
    have hbr : 0 < 2*d j + T'*(1 - s j - s' j) := by
      have := hd j; positivity
    have hD : 0 ≤ s' j - s j := by
      rw [← key j] at r0; exact nonneg_of_mul_nonneg_left r0 hbr
    unfold G
    rw [← mul_div_assoc, le_div_iff₀ hp, ← key j]
    have := mul_nonneg hD (hd j).le
    linarith
  have s1 := Finset.sum_le_sum up
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hA, ← hA'] at s1
  have s2 := G_sum (Finset.univ.erase k) s s' h.nonneg h'.nonneg (by rw [← hA, ← hA']; exact hAA)
  rw [← hA, ← hA'] at s2
  -- the falling one
  have low : (T-T')*G A A' < T'*(A' - A) := by
    have hp : 0 < 1 - A - A' := by linarith
    unfold G
    rw [← mul_div_assoc, div_lt_iff₀ hp]
    have kk := key k
    rw [eA, eA'] at kk hk
    have := mul_pos (show 0 < A' - A by linarith) (hd k)
    linarith
  have s3 := mul_le_mul_of_nonneg_left s2 (by linarith : 0 ≤ T-T')
  linarith

/-- **Step 1**: at most one non-extreme equilibrium. -/
theorem step1 (hd : ∀ i, 0 < d i) (h : Sys d B s T) (h' : Sys d B s' T') : s = s' ∧ T = T' := by
  have hT : T = T' := le_antisymm (not_lt.mp (step1_lt hd h h')) (not_lt.mp (step1_lt hd h' h))
  subst hT
  refine ⟨?_, rfl⟩
  have key : ∀ i, (s' i - s i)*(2*d i + T*(1 - s i - s' i)) = 0 := fun i => by
    linear_combination h.eq i - h'.eq i
  have hT := h.T_pos
  have z : ∀ i, s i + s' i ≤ 1 → s' i = s i := fun i hi => by
    have hbr : 0 < 2*d i + T*(1 - s i - s' i) := by
      have h1 := hd i
      have h2 := mul_nonneg hT.le (by linarith : 0 ≤ 1 - s i - s' i)
      linarith
    linarith [(mul_eq_zero.mp (key i)).resolve_right hbr.ne']
  by_cases hk : ∃ k, 1 < s k + s' k
  · obtain ⟨k, hk⟩ := hk
    have o : ∀ j ∈ Finset.univ.erase k, s' j = s j := fun j hj => by
      have a1 := sum_split s k
      have a2 := sum_split s' k
      rw [h.sum] at a1
      rw [h'.sum] at a2
      have l1 := Finset.single_le_sum (fun i _ => h.nonneg i) hj
      have l2 := Finset.single_le_sum (fun i _ => h'.nonneg i) hj
      exact z j (by linarith)
    funext i
    by_cases hi : i = k
    · have a1 := sum_split s k
      have a2 := sum_split s' k
      rw [h.sum] at a1
      rw [h'.sum, Finset.sum_congr rfl o] at a2
      rw [hi]; linarith
    · exact (o i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)).symm
  · push Not at hk
    funext i; exact (z i (hk i)).symm

/-- **Step 2**: not both an extreme and a non-extreme equilibrium. -/
theorem step2 (hd : ∀ i, 0 < d i) (h : Sys d B s T) (k : I) : ¬ Ext d B k := by
  intro hE
  unfold Ext at hE
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i ∈ Finset.univ.erase k, s i := ⟨_, rfl⟩
  have eA : s k = 1 - A := by have := sum_split s k; rw [h.sum, ← hA] at this; linarith
  have A0 : 0 < A := by linarith [h.lt_one k]
  have e1 := h.eq k
  rw [eA] at e1
  have e2 : T*(A*(1-A)) ≤ ∑ i ∈ Finset.univ.erase k, d i*B i := by
    have e3 : T*(A*(1-A)) = ∑ i ∈ Finset.univ.erase k, T*(s i*(1-A)) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← hA]
    rw [e3]
    refine Finset.sum_le_sum fun j hj => ?_
    have l1 : s j ≤ A := hA ▸ Finset.single_le_sum (fun i _ => h.nonneg i) hj
    rw [h.eq j]
    have a1 := mul_nonneg h.T_pos.le (mul_nonneg (h.nonneg j) (sub_nonneg.mpr l1))
    have a2 := mul_nonneg (hd j).le (h.nonneg j)
    linarith
  have := mul_pos (hd k) A0
  linarith

/-- Lemma 3.5: only one trader can satisfy (3.6). -/
lemma ext_unique (hd : ∀ i, 0 < d i) (hB : ∀ i, 0 ≤ B i) {k l : I} (hk : Ext d B k)
    (hl : Ext d B l) : k = l := by
  by_contra hne
  unfold Ext at hk hl
  have a1 := Finset.single_le_sum (f := fun i => d i*B i)
    (fun i _ => mul_nonneg (hd i).le (hB i)) (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ l⟩)
  have a2 := Finset.single_le_sum (f := fun i => d i*B i)
    (fun i _ => mul_nonneg (hd i).le (hB i)) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
  linarith [hd k, hd l]

end

end AKV
