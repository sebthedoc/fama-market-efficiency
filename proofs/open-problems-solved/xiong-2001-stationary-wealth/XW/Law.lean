import XW.LawPhi

/-! STEPS45.md, Step D: a stationary law of positive wealth forces `ρ - r ≤ C1`. -/

open Filter Topology MeasureTheory Set

noncomputable section

namespace XW

variable {P : Par} {X : ℝ × ℝ → ℝ} {c2 N0 : ℝ} {μ : Measure (ℝ × ℝ)}

/-- `Z = ε (2 log(1+W) - log W + Φ + y²) + Φ + log(W+d)`. -/
def ZZ (P : Par) (X : ℝ × ℝ → ℝ) (c2 N0 ε d : ℝ) (q : ℝ × ℝ) : ℝ :=
  ε*((2*Real.log (1+q.2) - Real.log q.2) + (Phi P X c2 N0 q + (0*q.1^4 + 1*q.1^2 + 0)))
    + (Phi P X c2 N0 q + Real.log (q.2+d))

lemma C2_logs {p : ℝ × ℝ} (hp : p ∈ pos) :
    C2 (fun q : ℝ × ℝ => 2*Real.log (1+q.2) - Real.log q.2) p := by
  have hW : 0 < p.2 := hp
  exact (contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_snd).log (by positivity))).sub
    (contDiffAt_snd.log hW.ne')

lemma C2_logd {d : ℝ} (hd : 0 < d) {p : ℝ × ℝ} (hp : p ∈ pos) :
    C2 (fun q : ℝ × ℝ => Real.log (q.2+d)) p := by
  have hW : 0 < p.2 := hp
  exact (contDiffAt_snd.add contDiffAt_const).log (by positivity)

lemma C2_ZZ (B : Bounds P X c2 N0) {ε d : ℝ} (hd : 0 < d) {p : ℝ × ℝ} (hp : p ∈ pos) :
    C2 (ZZ P X c2 N0 ε d) p :=
  (contDiffAt_const.mul ((C2_logs hp).add ((C2_Phi (B.smooth p hp)).add (C2_poly _ _ _)))).add
    ((C2_Phi (B.smooth p hp)).add (C2_logd hd hp))

lemma gen_ZZ_le (hl : 0 < P.lam) (hr : 0 < P.r) (hk : 0 < P.k) (hδ : 0 ≤ P.ρ - P.r)
    (hc : 0 ≤ c2) (hN : 0 ≤ N0) (B : Bounds P X c2 N0) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {p : ℝ × ℝ} (hp : p ∈ pos) : gen P X (ZZ P X c2 N0 ε d) p ≤
      (ε*(P.ρ - P.r + C1 P c2 N0 + P.σy^2) + C1 P c2 N0) - (P.ρ - P.r)*(p.2/(p.2+d)) := by
  have h1 := C2_logs hp
  have h2 := C2_Phi (P := P) (c2 := c2) (N0 := N0) (B.smooth p hp)
  have h3 : C2 (fun q : ℝ × ℝ => 0*q.1^4 + 1*q.1^2 + 0) p := C2_poly _ _ _
  have h4 := C2_logd hd hp
  have e : gen P X (ZZ P X c2 N0 ε d) p = _ :=
    gen_add P X (contDiffAt_const.mul (h1.add (h2.add h3))) (h2.add h4)
  rw [e, gen_cmul P X ε (h1.add (h2.add h3)), gen_add P X h1 (h2.add h3), gen_add P X h2 h3,
    gen_add P X h2 h4, gen_poly]
  have a1 := gen_logs (X := X) hp hδ
  have a2 := gen_logd (P := P) (X := X) hd hp
  have a3 := main_ineq hl hr hk hc hN B hp
  have a4 : 0 ≤ P.lam*p.1^2 := by positivity
  have a5 := mul_le_mul_of_nonneg_left (show gen P X (fun q => 2*Real.log (1+q.2) - Real.log q.2) p
    + (gen P X (Phi P X c2 N0) p + (-(P.lam*p.1)*(4*0*p.1^3 + 2*1*p.1) + P.σy^2/2*(12*0*p.1^2 + 2*1)))
    ≤ P.ρ - P.r + C1 P c2 N0 + P.σy^2 by linarith) hε.le
  linarith

/-- `Z` tends to infinity at the edge. -/
lemma ZZ_proper (hl : 0 < P.lam) (hr : 0 < P.r) (hc : 0 ≤ c2) (hN : 0 ≤ N0)
    (B : Bounds P X c2 N0) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (M : ℝ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ pos ∧
      ∀ p ∈ pos, ZZ P X c2 N0 ε d p ≤ M → p ∈ K := by
  obtain ⟨m, hm⟩ : ∃ m, m = (M - Real.log d)/ε := ⟨_, rfl⟩
  refine ⟨Icc (-(m+1)) (m+1) ×ˢ Icc (Real.exp (-m)) (Real.exp m), isCompact_Icc.prod isCompact_Icc,
    fun p hp => (Real.exp_pos _).trans_le hp.2.1, fun p hp hM => ?_⟩
  have hW : 0 < p.2 := hp
  have b1 := Phi_nonneg hl hr hc hN B hp
  have b2 : Real.log d ≤ Real.log (p.2+d) := Real.log_le_log hd (by linarith)
  have b3 : 0 ≤ Real.log (1+p.2) := Real.log_nonneg (by linarith)
  have b4 : Real.log p.2 ≤ Real.log (1+p.2) := Real.log_le_log hW (by linarith)
  have b5 := mul_nonneg hε.le b1
  have b6 : (2*Real.log (1+p.2) - Real.log p.2) + p.1^2 ≤ m := by
    rw [hm, le_div_iff₀ hε]
    unfold ZZ at hM
    linarith
  have y2 := sq_nonneg p.1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [sq_nonneg (p.1+1)]
  · nlinarith [sq_nonneg (p.1-1)]
  · exact (Real.le_log_iff_exp_le hW).mp (by linarith)
  · exact (Real.log_le_iff_le_exp hW).mp (by linarith)

/-- **Steps 4 and 5.** If `(y, W)` has a stationary law of positive wealth, then `ρ - r ≤ C1`, and
`C1` does not contain `ρ`. -/
theorem Law.bound (hP : P.Admissible) (hc : 0 ≤ c2) (hN : 0 ≤ N0) (B : Bounds P X c2 N0)
    (I : Invariant P X μ) : P.ρ - P.r ≤ C1 P c2 N0 := by
  have hl := hP.lam
  have hr := hP.r
  have hk := hP.k
  have hδ : 0 ≤ P.ρ - P.r := sub_nonneg.mpr hP.ρ.le
  have := I.prob
  have cx : ∀ d : ℝ, 0 < d → ContinuousOn (fun p : ℝ × ℝ => p.2/(p.2+d)) pos := fun d hd =>
    continuousOn_snd.div (continuousOn_snd.add continuousOn_const) fun p hp => by
      have : 0 < p.2 := hp
      exact (by linarith : 0 < p.2+d).ne'
  have bx : ∀ d : ℝ, 0 < d → ∀ p ∈ pos, 0 ≤ p.2/(p.2+d) ∧ p.2/(p.2+d) ≤ 1 := fun d hd p hp => by
    have : 0 < p.2 := hp
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have nx : ∀ d : ℝ, 0 < d → ∀ᵐ p ∂μ, ‖p.2/(p.2+d)‖ ≤ 1 := fun d hd => by
    filter_upwards [I.positive] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (bx d hd p hp).1]; exact (bx d hd p hp).2
  have ix : ∀ d : ℝ, 0 < d → Integrable (fun p : ℝ × ℝ => p.2/(p.2+d)) μ := fun d hd =>
    Integrable.of_bound (aesm_of_pos I.positive (cx d hd)) 1 (nx d hd)
  -- for every `d`
  have main : ∀ d : ℝ, 0 < d → (P.ρ - P.r)*∫ p, p.2/(p.2+d) ∂μ ≤ C1 P c2 N0 := by
    intro d hd
    have key : ∀ ε : ℝ, 0 < ε → (P.ρ - P.r)*∫ p, p.2/(p.2+d) ∂μ ≤
        C1 P c2 N0 + ε*(P.ρ - P.r + C1 P c2 N0 + P.σy^2) := by
      intro ε hε
      set A := ε*(P.ρ - P.r + C1 P c2 N0 + P.σy^2) + C1 P c2 N0 with hA
      have t := trunc I B.smooth B.amp_ne (fun p hp => C2_ZZ (ε := ε) B hd hp)
        (ZZ_proper hl hr hc hN B hε hd)
        (F := fun p => A - (P.ρ - P.r)*(p.2/(p.2+d)))
        (continuousOn_const.sub (continuousOn_const.mul (cx d hd)))
        (B := |A| + (P.ρ - P.r)) (fun p hp => by
          have h1 := mul_nonneg hδ (bx d hd p hp).1
          have h2 := mul_le_mul_of_nonneg_left (bx d hd p hp).2 hδ
          rw [abs_le]
          constructor <;> linarith [neg_abs_le A, le_abs_self A])
        (fun p hp => gen_ZZ_le hl hr hk hδ hc hN B hε hd hp)
      rw [integral_sub (integrable_const _) ((ix d hd).const_mul _), integral_const_mul,
        integral_const] at t
      simp at t
      linarith
    have lim : Tendsto (fun ε : ℝ => C1 P c2 N0 + ε*(P.ρ - P.r + C1 P c2 N0 + P.σy^2)) (𝓝[>] 0)
        (𝓝 (C1 P c2 N0)) := by
      have : Continuous fun ε : ℝ => C1 P c2 N0 + ε*(P.ρ - P.r + C1 P c2 N0 + P.σy^2) := by
        fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    exact ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
  -- `d → 0`
  have hdn : ∀ n : ℕ, (0:ℝ) < 1/((n:ℝ)+1) := fun n => by positivity
  have lim : Tendsto (fun n : ℕ => ∫ p, p.2/(p.2+1/((n:ℝ)+1)) ∂μ) atTop (𝓝 (∫ _, (1:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => aesm_of_pos I.positive (cx _ (hdn n))) (integrable_const _)
      (fun n => nx _ (hdn n)) ?_
    filter_upwards [I.positive] with p hp
    have hW : 0 < p.2 := hp
    have h := (tendsto_const_nhds (x := p.2)).div
      ((tendsto_const_nhds (x := p.2)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (by rw [add_zero]; exact hW.ne')
    rwa [add_zero, div_self hW.ne'] at h
  have l2 := lim.const_mul (P.ρ - P.r)
  have e1 : ∫ _, (1:ℝ) ∂μ = 1 := by simp
  rw [e1, mul_one] at l2
  exact le_of_tendsto' l2 fun n => main _ (hdn n)

/-- The example of PROOF.md, with `c2 = σy²/(4r)` and `N0 = 2 (k(λ+r)/σF²)²`: here `ρ - r = 1`. -/
theorem C1_example : C1 ⟨1, 1/10, 1, 1, 1, 2⟩ (1/400) 8 < 1 := by
  unfold C1 q0 M1 q2 M2 q4 KK; norm_num

end XW
#print axioms XW.Law.bound
#print axioms XW.C1_example
