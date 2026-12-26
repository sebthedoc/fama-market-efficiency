import KV.ExistW1

/-!
# A positive solution of (W) between 0 and an upper solution
-/

open Filter Topology Set

namespace KV
namespace Params
variable {p : Params} {X : ℝ → ℝ}

/-- The source of (W). -/
noncomputable def Esrc (p : Params) (y : ℝ) : ℝ := Real.exp (-y / p.γ)

lemma Esrc_pos (y : ℝ) : 0 < p.Esrc y := Real.exp_pos _

lemma Esrc_eq (y : ℝ) : p.Esrc y = Real.exp (-(1 / p.γ) * y) := by
  unfold Esrc; congr 1; ring

lemma continuous_Esrc : Continuous p.Esrc := by unfold Esrc; fun_prop

lemma hasDerivAt_ex (μ y : ℝ) :
    HasDerivAt (fun y => Real.exp (-μ * y)) (-μ * Real.exp (-μ * y)) y := by
  have h := ((hasDerivAt_id y).const_mul (-μ)).exp
  simp only [id, mul_one] at h
  rwa [mul_comm] at h

lemma hasDerivAt_ex' (A μ y : ℝ) :
    HasDerivAt (fun y => A * Real.exp (-μ * y)) (-μ * A * Real.exp (-μ * y)) y :=
  ((hasDerivAt_ex μ y).const_mul A).congr_deriv (by ring)

/-- The upper solution `c₁ e^{-y/γ} + c₂ e^{-y}` and its derivatives. -/
noncomputable def Uf (p : Params) (c₁ c₂ y : ℝ) : ℝ :=
  c₁ * Real.exp (-(1 / p.γ) * y) + c₂ * Real.exp (-1 * y)
noncomputable def Uf1 (p : Params) (c₁ c₂ y : ℝ) : ℝ :=
  -(1 / p.γ) * c₁ * Real.exp (-(1 / p.γ) * y) + -1 * c₂ * Real.exp (-1 * y)
noncomputable def Uf2 (p : Params) (c₁ c₂ y : ℝ) : ℝ :=
  -(1 / p.γ) * (-(1 / p.γ) * c₁) * Real.exp (-(1 / p.γ) * y) + -1 * (-1 * c₂) * Real.exp (-1 * y)

lemma dUf (c₁ c₂ y : ℝ) : HasDerivAt (p.Uf c₁ c₂) (p.Uf1 c₁ c₂ y) y :=
  (hasDerivAt_ex' _ _ _).add (hasDerivAt_ex' _ _ _)
lemma dUf1 (c₁ c₂ y : ℝ) : HasDerivAt (p.Uf1 c₁ c₂) (p.Uf2 c₁ c₂ y) y :=
  (hasDerivAt_ex' _ _ _).add (hasDerivAt_ex' _ _ _)

lemma Uf_nonneg {c₁ c₂ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (y : ℝ) : 0 ≤ p.Uf c₁ c₂ y := by
  unfold Uf; positivity

lemma QInf_pos' : 0 < p.QInf := by
  have h1 : 0 < p.ρ - p.r := sub_pos.mpr p.r_lt_ρ
  have := p.r_pos; have := p.γ_pos
  unfold QInf; positivity

/-- The operator of (W) on `c₁ e^{-y/γ} + c₂ e^{-y}`. -/
lemma Uf_op (c₁ c₂ y : ℝ) :
    p.bfun X y * (p.Uf2 c₁ c₂ y + p.Uf1 c₁ c₂ y) + (p.ρ - p.r) * p.Uf1 c₁ c₂ y
      - p.r * p.Uf c₁ c₂ y + p.Esrc y
    = (c₁ * (p.bfun X y * (1 - p.γ) / p.γ ^ 2 - p.QInf) + 1) * Real.exp (-(1 / p.γ) * y)
      - c₂ * p.ρ * Real.exp (-1 * y) := by
  have := p.γ_pos.ne'
  rw [Esrc_eq]; unfold Uf Uf1 Uf2 QInf
  field_simp
  ring

lemma exists_sup (hX : p.IsX X) : ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
    ∀ y, p.Sup X p.Esrc (p.Uf c₁ c₂) (p.Uf1 c₁ c₂) (p.Uf2 c₁ c₂) y := by
  have hQ := p.QInf_pos'
  have hγ := p.γ_pos
  have hρ : 0 < p.ρ := p.r_pos.trans p.r_lt_ρ
  rcases le_or_gt 1 p.γ with h1 | h1
  · refine ⟨1 / p.QInf, 0, by positivity, le_rfl, fun y => ?_⟩
    unfold Sup; rw [Uf_op]
    have hb := hX.b_pos y
    have h2 : p.bfun X y * (1 - p.γ) / p.γ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)) (by positivity)
    have h3 : 1 / p.QInf * (p.bfun X y * (1 - p.γ) / p.γ ^ 2 - p.QInf) + 1
        = 1 / p.QInf * (p.bfun X y * (1 - p.γ) / p.γ ^ 2) := by field_simp; ring
    rw [h3, zero_mul, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2) (Real.exp_pos _).le
  · have h1' : 0 < 1 - p.γ := by linarith
    obtain ⟨Y, hY⟩ := (eventually_atBot.mp (hX.b_bdd
      (c := p.QInf / 2 * p.γ ^ 2 / (1 - p.γ)) (by positivity)))
    set M := 2 / p.QInf * (p.binf * (1 - p.γ) / p.γ ^ 2) + 1 with hM
    have hM0 : 0 < M := by have := p.binf_pos; positivity
    refine ⟨2 / p.QInf, M * Real.exp (-(1 / p.γ - 1) * Y) / p.ρ, by positivity, by positivity,
      fun y => ?_⟩
    unfold Sup; rw [Uf_op]
    have hE : 0 < Real.exp (-(1 / p.γ) * y) := Real.exp_pos _
    have hE1 : 0 < Real.exp (-1 * y) := Real.exp_pos _
    have hc : M * Real.exp (-(1 / p.γ - 1) * Y) / p.ρ * p.ρ
        = M * Real.exp (-(1 / p.γ - 1) * Y) := by field_simp
    rw [hc]
    rcases le_total y Y with hy | hy
    · have h2 : p.bfun X y * (1 - p.γ) / p.γ ^ 2 ≤ p.QInf / 2 := by
        have := (hY y hy).le
        rw [le_div_iff₀ h1'] at this
        rw [div_le_iff₀ (by positivity)]
        exact this
      have h3 : 2 / p.QInf * (p.bfun X y * (1 - p.γ) / p.γ ^ 2 - p.QInf) + 1 ≤ 0 := by
        have h4 : 2 / p.QInf * (p.bfun X y * (1 - p.γ) / p.γ ^ 2 - p.QInf)
            ≤ 2 / p.QInf * (p.QInf / 2 - p.QInf) := by gcongr
        have h5 : 2 / p.QInf * (p.QInf / 2 - p.QInf) = -1 := by field_simp; ring
        linarith
      have h6 := mul_nonpos_of_nonpos_of_nonneg h3 hE.le
      have h7 : 0 < M * Real.exp (-(1 / p.γ - 1) * Y) * Real.exp (-1 * y) := by positivity
      linarith
    · have h2 : 2 / p.QInf * (p.bfun X y * (1 - p.γ) / p.γ ^ 2 - p.QInf) + 1 ≤ M := by
        have h4 : p.bfun X y * (1 - p.γ) / p.γ ^ 2 - p.QInf ≤ p.binf * (1 - p.γ) / p.γ ^ 2 := by
          have : p.bfun X y * (1 - p.γ) / p.γ ^ 2 ≤ p.binf * (1 - p.γ) / p.γ ^ 2 := by
            have := (hX.b_lt y).le; gcongr
          linarith
        have h5 : 2 / p.QInf * (p.bfun X y * (1 - p.γ) / p.γ ^ 2 - p.QInf)
            ≤ 2 / p.QInf * (p.binf * (1 - p.γ) / p.γ ^ 2) := by gcongr
        linarith
      have h3 : Real.exp (-(1 / p.γ) * y)
          ≤ Real.exp (-(1 / p.γ - 1) * Y) * Real.exp (-1 * y) := by
        rw [← Real.exp_add]
        have h6 : 0 ≤ 1 / p.γ - 1 := by
          rw [sub_nonneg, le_div_iff₀ hγ]; linarith
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h7 := mul_le_mul_of_nonneg_right h2 hE.le
      have h8 := mul_le_mul_of_nonneg_left h3 hM0.le
      linarith

/-- A homogeneous solution with two zeros vanishes between them. -/
lemma LSol.zero_between (hX : p.IsX X) {φ ψ : ℝ → ℝ} (H : p.LSol X (fun _ => 0) φ ψ) {a b : ℝ}
    (ha : φ a = 0) (hb : φ b = 0) : ∀ y ∈ Icc a b, φ y = 0 := by
  intro y hy
  have h1 := H.nonneg hX (fun _ => le_rfl) ha hb y hy
  have h2 := H.neg.nonneg hX (fun _ => le_rfl) (a := a) (b := b) (neg_eq_zero.mpr ha)
    (neg_eq_zero.mpr hb) y hy
  linarith

lemma LSol.ne_zero (hX : p.IsX X) {φ ψ : ℝ → ℝ} (H : p.LSol X (fun _ => 0) φ ψ)
    (h0 : φ 0 = 0) (h1 : ψ 0 = 1) {y : ℝ} (hy : 0 < y) : φ y ≠ 0 := by
  intro hc
  have h2 := H.zero_between hX h0 hc
  have h3 := (sign_of_deriv_pos (H.dw 0) (by rw [h1]; exact one_pos) h0).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t, ht, ht2⟩ := (h3.and (Ioo_mem_nhdsGT hy)).exists
  have := ht.1 ht2.1
  rw [h2 t ⟨ht2.1.le, ht2.2.le⟩] at this
  exact lt_irrefl _ this

/-- Between 0 and `U` on an interval with zero values at the ends. -/
lemma LSol.between (hX : p.IsX X) {w v : ℝ → ℝ} (H : p.LSol X p.Esrc w v) {c₁ c₂ : ℝ}
    (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂)
    (hU : ∀ y, p.Sup X p.Esrc (p.Uf c₁ c₂) (p.Uf1 c₁ c₂) (p.Uf2 c₁ c₂) y)
    {a b : ℝ} (ha : w a = 0) (hb : w b = 0) : ∀ y ∈ Icc a b, 0 ≤ w y ∧ w y ≤ p.Uf c₁ c₂ y := by
  intro y hy
  constructor
  · exact H.nonneg hX (fun y => (p.Esrc_pos y).le) ha hb y hy
  · have := nonneg_Icc (fun y => (dUf c₁ c₂ y).sub (H.dw y)) (fun y => (dUf1 c₁ c₂ y).sub (H.dv y))
      (a := a) (b := b) (fun y _ h0 h1 => Sup.op hX (hU y) h0 h1)
      (by show 0 ≤ p.Uf c₁ c₂ a - w a; rw [ha, sub_zero]; exact Uf_nonneg h1 h2 a)
      (by show 0 ≤ p.Uf c₁ c₂ b - w b; rw [hb, sub_zero]; exact Uf_nonneg h1 h2 b) y hy
    exact sub_nonneg.mp this

lemma cramer {a b c d e f : ℝ} (hD : a * d - c * b ≠ 0) :
    e + (-e * d + f * b) / (a * d - c * b) * a + (-a * f + c * e) / (a * d - c * b) * b = 0 ∧
    f + (-e * d + f * b) / (a * d - c * b) * c + (-a * f + c * e) / (a * d - c * b) * d = 0 := by
  obtain ⟨D, h⟩ : ∃ D, D = a * d - c * b := ⟨_, rfl⟩
  rw [← h] at hD ⊢
  constructor <;> (field_simp; rw [h]; ring)

theorem exists_between (hX : p.IsX X) : ∃ w v : ℝ → ℝ, ∃ c₁ c₂ : ℝ, p.LSol X p.Esrc w v ∧
    0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ y, 0 ≤ w y ∧ w y ≤ p.Uf c₁ c₂ y := by
  obtain ⟨c₁, c₂, h1, h2, hU⟩ := exists_sup hX
  obtain ⟨w₀, v₀, H₀, a0, -⟩ := exists_LSol hX p.continuous_Esrc 0 0
  obtain ⟨w₁, v₁, H₁, a1, -⟩ := exists_LSol hX (continuous_const (y := (0:ℝ))) 1 0
  obtain ⟨w₂, v₂, H₂, a2, b2⟩ := exists_LSol hX (continuous_const (y := (0:ℝ))) 0 1
  -- the solution with value 0 at both ends
  have key : ∀ n : ℕ, ∃ s t : ℝ, ∀ y ∈ Icc (-((n : ℝ) + 1)) (n + 1),
      0 ≤ w₀ y + s * w₁ y + t * w₂ y ∧ w₀ y + s * w₁ y + t * w₂ y ≤ p.Uf c₁ c₂ y := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    set N : ℝ := n + 1
    have hne := H₂.ne_zero hX a2 b2 hn
    have hD : w₁ (-N) * w₂ N - w₁ N * w₂ (-N) ≠ 0 := by
      intro hD
      have H3 := LSol.comb (p := p) (X := X) (h := fun _ => 0) (w₀ := fun _ => 0) (v₀ := fun _ => 0)
        ⟨fun y => hasDerivAt_const y 0, fun y => by simpa using hasDerivAt_const y (0:ℝ)⟩
        H₁ H₂ (w₂ N) (-w₁ N)
      have := H3.zero_between hX (a := -N) (b := N) (by linarith) (by ring) 0
        ⟨by linarith, hn.le⟩
      simp only [a1, a2] at this
      exact hne (by linarith)
    refine ⟨(-w₀ (-N) * w₂ N + w₀ N * w₂ (-N)) / (w₁ (-N) * w₂ N - w₁ N * w₂ (-N)),
      (-w₁ (-N) * w₀ N + w₁ N * w₀ (-N)) / (w₁ (-N) * w₂ N - w₁ N * w₂ (-N)), ?_⟩
    exact (H₀.comb H₁ H₂ _ _).between hX h1 h2 hU
      (cramer hD).1 (cramer hD).2
  choose s t hst using key
  have hne := H₂.ne_zero hX a2 b2 one_pos
  set U := p.Uf c₁ c₂ with hUdef
  -- the two numbers stay in a compact set
  have hs : ∀ n, s n ∈ Icc 0 (U 0) := fun n => by
    have := hst n 0 ⟨by linarith [(by positivity : (0:ℝ) < n + 1)], by positivity⟩
    rw [a0, a1, a2] at this
    simpa using this
  set B := (U 1 + |w₀ 1| + U 0 * |w₁ 1|) / |w₂ 1| with hB
  have ht : ∀ n, t n ∈ Icc (-B) B := fun n => by
    have h3 := hst n 1 ⟨by linarith [(by positivity : (0:ℝ) < n + 1)], by
      linarith [(by positivity : (0:ℝ) ≤ n)]⟩
    rw [mem_Icc, ← abs_le, hB, le_div_iff₀ (abs_pos.mpr hne), ← abs_mul]
    have h4 : |s n * w₁ 1| ≤ U 0 * |w₁ 1| := by
      rw [abs_mul, abs_of_nonneg (hs n).1]; exact mul_le_mul_of_nonneg_right (hs n).2 (abs_nonneg _)
    have h5 := abs_le.mp h4
    have h6 := neg_abs_le (w₀ 1)
    have h7 := le_abs_self (w₀ 1)
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]
  obtain ⟨⟨a, b⟩, -, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := fun n => (s n, t n)) (fun n => ⟨hs n, ht n⟩)
  have la : Tendsto (fun n => s (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have lb : Tendsto (fun n => t (φ n)) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
  refine ⟨_, _, c₁, c₂, H₀.comb H₁ H₂ a b, h1, h2, fun y => ?_⟩
  have l : Tendsto (fun n => w₀ y + s (φ n) * w₁ y + t (φ n) * w₂ y) atTop
      (𝓝 (w₀ y + a * w₁ y + b * w₂ y)) :=
    ((la.mul_const _).const_add _).add (lb.mul_const _)
  have hev : ∀ᶠ n in atTop, y ∈ Icc (-((φ n : ℝ) + 1)) (φ n + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_ge |y|
    filter_upwards [eventually_ge_atTop m] with n hn
    have h3 : (m : ℝ) ≤ φ n := by exact_mod_cast hn.trans (hφ.id_le n)
    exact abs_le.mp (by linarith)
  exact ⟨ge_of_tendsto l (hev.mono fun n hn => (hst _ y hn).1),
    le_of_tendsto l (hev.mono fun n hn => (hst _ y hn).2)⟩

end Params
end KV
#print axioms KV.Params.exists_between
