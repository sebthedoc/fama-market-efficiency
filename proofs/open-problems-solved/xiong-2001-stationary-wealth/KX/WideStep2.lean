import KX.Wide
import XW.Step2

/-!
PROOF.md, Step 2 for the wide class: `H ≤ α (θ-θbar)² + c` by the maximum principle.
-/

open Filter Topology Set XW

noncomputable section

namespace KX

/-- A maximum principle on the half plane. `μ > 0` is the room left in the generator inequality. -/
theorem wide_max {G : Gen} (hl : 0 < G.lam) (hσ : 0 < G.σ) {H : ℝ × ℝ → ℝ} {α c μ : ℝ} (hμ : 0 < μ)
    (hφ : ∀ y : ℝ, 0 ≤ α*y^2 + c) (hH : ∀ p ∈ pos, C2 H p)
    (hL : ∀ p ∈ pos, α*(p.1-G.m)^2 + c < H p →
      μ + (-(G.lam*(p.1-G.m))*(2*α*(p.1-G.m)) + G.σ^2/2*(2*α)) ≤ G.L H p)
    (hz : ∀ R : ℝ, ∃ d > 0, ∀ p ∈ pos, |p.1| ≤ R → p.2 < d → H p ≤ α*(p.1-G.m)^2 + c)
    (hi : ∀ R : ℝ, ∃ M : ℝ, ∀ p ∈ pos, |p.1| ≤ R → M < p.2 → H p ≤ α*(p.1-G.m)^2 + c)
    {C : ℝ} {N : ℕ} (hG : ∀ p ∈ pos, H p ≤ C*(1+(p.1-G.m)^2)^N) :
    ∀ p ∈ pos, H p ≤ α*(p.1-G.m)^2 + c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p₀, h0, hlt⟩ := hcon
  obtain ⟨K, hK0, hK⟩ := pen_bound N hl hσ
  obtain ⟨t, ht⟩ : ∃ t, t = (1+(p₀.1-G.m)^2)^(N+1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ*K < μ ∧ δ*t < H p₀ - (α*(p₀.1-G.m)^2 + c) := by
    have a1 : 0 < H p₀ - (α*(p₀.1-G.m)^2 + c) := by linarith
    generalize H p₀ - (α*(p₀.1-G.m)^2 + c) = u at *
    refine ⟨min (μ/(2*(K+1))) (u/(2*t)), by positivity, ?_, ?_⟩
    · calc _ ≤ μ/(2*(K+1))*K := mul_le_mul_of_nonneg_right (min_le_left _ _) hK0
        _ < μ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    · calc _ ≤ u/(2*t)*t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le
        _ = u/2 := by field_simp
        _ < _ := by linarith
  have cφ : ContDiff ℝ 2 (fun q : ℝ × ℝ => α*(q.1-G.m)^2 + c) := by fun_prop
  have cpen : ContDiff ℝ 2 (fun q : ℝ × ℝ => (1+(q.1-G.m)^2)^(N+1)) := by fun_prop
  set g : ℝ × ℝ → ℝ := fun q => H q + ((-1)*(α*(q.1-G.m)^2 + c)
    + (-δ)*(1+(q.1-G.m)^2)^(N+1)) with hg
  have cont : ContinuousOn g pos :=
    (show ContinuousOn H pos from fun q hq => (hH q hq).continuousAt.continuousWithinAt).add
      ((continuous_const.mul cφ.continuous).add (continuous_const.mul cpen.continuous)).continuousOn
  set B := |C|/δ + 1 with hB
  obtain ⟨w₁, hw₁, hz1⟩ := hz (|G.m| + B)
  obtain ⟨M, hi1⟩ := hi (|G.m| + B)
  have ppos : ∀ y : ℝ, 0 < δ*(1+y^2)^(N+1) := fun y => by positivity
  obtain ⟨p, hp, hgp, hmax⟩ := exists_max (g := g) cont hw₁ (R := |G.m| + B) (M := M) (by
    intro q hq hcase
    have hpp := ppos (q.1-G.m)
    have hph := hφ (q.1-G.m)
    simp only [hg]
    by_cases hqR : |G.m| + B < |q.1|
    · have h1 := abs_sub_abs_le_abs_sub q.1 G.m
      have h2 : B < |q.1-G.m| := by linarith
      have h3 : |C| ≤ δ*(1+(q.1-G.m)^2) := by
        have h4 : 0 ≤ |C|/δ := by positivity
        have h5 : |C|/δ ≤ (q.1-G.m)^2 := by rw [← sq_abs (q.1-G.m)]; nlinarith
        rw [div_le_iff₀ hδ] at h5; linarith
      have h4 : C*(1+(q.1-G.m)^2)^N ≤ δ*(1+(q.1-G.m)^2)^(N+1) := by
        rw [pow_succ (1+(q.1-G.m)^2) N]
        have := mul_le_mul_of_nonneg_right ((le_abs_self C).trans h3)
          (by positivity : 0 ≤ (1+(q.1-G.m)^2)^N)
        linarith
      linarith [hG q hq]
    · have hqR' := not_lt.mp hqR
      rcases hcase with h | h | h
      · exact absurd h hqR
      · linarith [hz1 q hq hqR' h]
      · linarith [hi1 q hq hqR' h]) h0 (by simp only [hg]; rw [ht] at hδ2; linarith)
  have cH := hH p hp
  have k1 : C2 (fun q : ℝ × ℝ => (-1)*(α*(q.1-G.m)^2 + c)) p :=
    contDiffAt_const.mul cφ.contDiffAt
  have k2 : C2 (fun q : ℝ × ℝ => (-δ)*(1+(q.1-G.m)^2)^(N+1)) p :=
    contDiffAt_const.mul cpen.contDiffAt
  have g1 := G.L_le_zero_of_max (cH.add (k1.add k2)) hmax
  have d1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => α*(y-G.m)^2 + c) ((fun y => 2*α*(y-G.m)) y) y :=
    fun y => ((((hasDerivAt_id y).sub_const G.m).pow 2).const_mul α |>.add_const c).congr_deriv
      (by simp; ring)
  have d2 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 2*α*(y-G.m)) ((fun _ => 2*α) y) y :=
    fun y => (((hasDerivAt_id y).sub_const G.m).const_mul (2*α)).congr_deriv (by simp)
  have e1 := fun y : ℝ => (pen_deriv N (y-G.m)).comp_sub_const y G.m
  have e2 := fun y : ℝ => (pen_deriv2 N (y-G.m)).comp_sub_const y G.m
  rw [Gen.L_add cH (k1.add k2), Gen.L_add k1 k2, Gen.L_cmul _ cφ.contDiffAt,
    Gen.L_cmul _ cpen.contDiffAt, Gen.L_fst d1 d2, Gen.L_fst e1 e2] at g1
  have hKp := mul_le_mul_of_nonneg_left (hK (p.1-G.m)) hδ.le
  have hLp := hL p hp (by
    have := ppos (p.1-G.m)
    simp only [hg] at hgp; linarith)
  linarith

variable {P : Par} {XA XB : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- The constants of Step 2 for the wide class. They do not contain `ρ`. -/
def wα (P : Par) : ℝ := P.kA*(P.lam+P.r)^2/(P.r*(P.r+2*P.lam))
def wc (P : Par) : ℝ := P.kA*P.θbar^2 + P.kB*P.θB^2/2 + 2*(wα P*P.σ^2/P.r)

lemma wα_pos (hP : P.Admissible) : 0 < wα P := by
  have := hP.kA; have := hP.r; have := hP.lam
  unfold wα; positivity
lemma wα_ge (hP : P.Admissible) : P.kA ≤ wα P := by
  have := hP.kA; have := hP.r; have := hP.lam
  unfold wα
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ P.kA*P.lam^2 := by positivity
  linarith
lemma wc_nonneg (hP : P.Admissible) : 0 ≤ wc P := by
  have := hP.kA; have := hP.kB; have := hP.r; have := hP.σ; have := wα_pos hP
  unfold wc; positivity

lemma sq_near {x x0 e R : ℝ} (h : |x - x0| < e) (he : e ≤ 1) (hx : |x0| ≤ R) :
    x*x ≤ x0*x0 + (2*R+1)*e := by
  have h0 := (abs_nonneg _).trans_lt h
  have h1 : x0*(x-x0) ≤ R*e := by
    calc _ ≤ |x0*(x-x0)| := le_abs_self _
      _ = |x0| * |x-x0| := abs_mul _ _
      _ ≤ _ := mul_le_mul hx h.le (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h2 : (x-x0)*(x-x0) ≤ e*1 := by
    rw [← abs_mul_abs_self]; exact mul_le_mul h.le (h.le.trans he) (abs_nonneg _) h0.le
  linarith

/-- `H → 0` as `W → 0`, locally uniformly. -/
lemma WideEquilibrium.zero (hP : P.Admissible) (h : WideEquilibrium P XA XB) (R ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ pos, |p.1| ≤ R → p.2 < δ → HH P XA XB p < ε := by
  have hkA := hP.kA
  have hkB := hP.kB
  obtain ⟨e, he⟩ : ∃ e, e = min 1 (ε/(P.kA+P.kB)) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1 := by rw [he]; exact min_le_left _ _
  have he2 : e*(P.kA+P.kB) ≤ ε := by
    rw [← le_div_iff₀ (by positivity), he]; exact min_le_right _ _
  obtain ⟨d1, h1, k1⟩ := h.zeroA R e he0
  obtain ⟨d2, h2, k2⟩ := h.zeroB R e he0
  refine ⟨min d1 d2, lt_min h1 h2, fun p hp hR hW => ?_⟩
  have a1 := sq_near (x0 := 0) (R := 0) (by simpa using k1 p hp hR (hW.trans_le (min_le_left _ _)))
    he1 (by simp)
  have a2 := sq_near (x0 := 0) (R := 0) (by simpa using k2 p hp hR (hW.trans_le (min_le_right _ _)))
    he1 (by simp)
  have b1 := mul_le_mul_of_nonneg_left a1 hkA.le
  have b2 := mul_le_mul_of_nonneg_left a2 hkB.le
  unfold HH; linarith

/-- The limit of `H` for large wealth, from above and locally uniformly. -/
lemma WideEquilibrium.inf (hP : P.Admissible) (h : WideEquilibrium P XA XB) (R ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ p ∈ pos, |p.1| ≤ R → M < p.2 →
      HH P XA XB p ≤ (P.kA*p.1^2 + P.kB*P.θB^2)/2 + ε := by
  have hkA := hP.kA
  have hkB := hP.kB
  obtain ⟨S, hS⟩ : ∃ S, S = 2*(|R|+|P.θB|)+1 := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = min 1 (ε/((P.kA+P.kB)*S)) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1 := by rw [he]; exact min_le_left _ _
  have he2 : e*((P.kA+P.kB)*S) ≤ ε := by
    rw [← le_div_iff₀ (by positivity), he]; exact min_le_right _ _
  obtain ⟨d1, k1⟩ := h.infinityA R e he0
  obtain ⟨d2, k2⟩ := h.infinityB R e he0
  refine ⟨max d1 d2, fun p hp hR hW => ?_⟩
  have a1 := sq_near (R := |R|+|P.θB|) (k1 p hp hR ((le_max_left _ _).trans_lt hW)) he1
    (by linarith [le_abs_self R, abs_nonneg P.θB])
  have a2 := sq_near (R := |R|+|P.θB|) (k2 p hp hR ((le_max_right _ _).trans_lt hW)) he1
    (by linarith [abs_nonneg R])
  rw [← hS] at a1 a2
  have b1 := mul_le_mul_of_nonneg_left a1 hkA.le
  have b2 := mul_le_mul_of_nonneg_left a2 hkB.le
  unfold HH; linarith

/-- The growth condition for `H`, in `θ - θbar`. -/
lemma WideEquilibrium.growthH (hP : P.Admissible) (h : WideEquilibrium P XA XB) :
    ∃ (C : ℝ) (N : ℕ), ∀ p ∈ pos, HH P XA XB p ≤ C*(1+(p.1-P.θbar)^2)^N := by
  have hkA := hP.kA
  have hkB := hP.kB
  obtain ⟨C, m, hC⟩ := h.growth
  refine ⟨(P.kA+P.kB)/2*(C*(2*(1+P.θbar^2))^m)^2, m*2, fun p hp => ?_⟩
  have h1 := hC p hp
  have hA := abs_nonneg (XA p)
  have hB := abs_nonneg (XB p)
  have hC0 : 0 ≤ C := by
    have : 0 ≤ C*(1+p.1^2)^m := by linarith
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have h2 : 1+p.1^2 ≤ 2*(1+P.θbar^2)*(1+(p.1-P.θbar)^2) := by
    nlinarith [sq_nonneg (p.1-2*P.θbar), sq_nonneg (P.θbar*(p.1-P.θbar))]
  have h3 : |XA p| + |XB p| ≤ C*(2*(1+P.θbar^2))^m*(1+(p.1-P.θbar)^2)^m := by
    refine h1.trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 m) hC0
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  have e : (C*(2*(1+P.θbar^2))^m)^2*(1+(p.1-P.θbar)^2)^(m*2)
      = (C*(2*(1+P.θbar^2))^m*(1+(p.1-P.θbar)^2)^m)^2 := by rw [pow_mul]; ring
  rw [mul_assoc, e]
  have a1 : XA p*XA p ≤ (|XA p|+|XB p|)^2 := by rw [← abs_mul_abs_self]; nlinarith
  have a2 : XB p*XB p ≤ (|XA p|+|XB p|)^2 := by rw [← abs_mul_abs_self]; nlinarith
  have b1 := mul_le_mul_of_nonneg_left (a1.trans h4) hkA.le
  have b2 := mul_le_mul_of_nonneg_left (a2.trans h4) hkB.le
  unfold HH; linarith

/-- Step 2 for the wide class. -/
theorem WideEquilibrium.bd (hP : P.Admissible) (h : WideEquilibrium P XA XB) (hp : p ∈ pos) :
    HH P XA XB p ≤ wα P*(p.1-P.θbar)^2 + wc P := by
  have hkA := hP.kA
  have hkB := hP.kB
  have hr := hP.r
  have hl := hP.lam
  have hσ := hP.σ
  have ha := wα_pos hP
  have hc := wc_nonneg hP
  obtain ⟨C, N, hG⟩ := h.growthH hP
  have hq : 0 < wα P*P.σ^2/P.r := by positivity
  have hrq : P.r*(wα P*P.σ^2/P.r) = wα P*P.σ^2 := by field_simp
  have hφ : ∀ y : ℝ, 0 ≤ wα P*y^2 + wc P := fun y => by positivity
  refine wide_max (G := P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)) hl hσ
    (μ := wα P*P.σ^2) (by positivity) hφ (fun q hq => C2_HH' (h.toSol.c2A hq) (h.toSol.c2B hq)) ?_ ?_ ?_ hG p hp
  · intro q hq0 hbig
    change wα P*(q.1-P.θbar)^2 + wc P < _ at hbig
    change wα P*P.σ^2 + (-(P.lam*(q.1-P.θbar))*(2*wα P*(q.1-P.θbar)) + P.σ^2/2*(2*wα P)) ≤ _
    rw [h.toSol.genH hP hq0]
    have hW : 0 < q.2 := hq0
    have v1 : 0 ≤ q.2*(P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).sq q :=
      mul_nonneg hW.le Gen.sq_nonneg'
    have v2 := mul_nonneg hkA.le (Gen.vsq_nonneg (G := P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB))
      (f := XA) (p := q))
    have v3 := mul_nonneg hkB.le (Gen.vsq_nonneg (G := P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB))
      (f := XB) (p := q))
    -- Young: `Σ k X f ≤ r H + S²/(2r)`
    have y1 : P.kA*(XA q*fA P q) + P.kB*(XB q*fB P)
        ≤ P.r*HH P XA XB q + (s2 P*(q.1-P.θbar)^2 + s0 P)/(2*P.r) := by
      have z := supply_le (P := P) (p := q) hkA
      have z1 : P.kA*(XA q*fA P q) + P.kB*(XB q*fB P)
          ≤ P.r*HH P XA XB q + (P.kA*(fA P q)^2 + P.kB*(fB P)^2)/(2*P.r) := by
        have e : P.r*HH P XA XB q + (P.kA*(fA P q)^2 + P.kB*(fB P)^2)/(2*P.r)
            - (P.kA*(XA q*fA P q) + P.kB*(XB q*fB P))
            = (P.kA*(P.r*XA q - fA P q)^2 + P.kB*(P.r*XB q - fB P)^2)/(2*P.r) := by
          unfold HH; field_simp; ring
        have : 0 ≤ (P.kA*(P.r*XA q - fA P q)^2 + P.kB*(P.r*XB q - fB P)^2)/(2*P.r) := by
          positivity
        linarith
      have z2 := div_le_div_of_nonneg_right z (by positivity : 0 ≤ 2*P.r)
      linarith
    have y2 : (s2 P*(q.1-P.θbar)^2 + s0 P)/(2*P.r) = (P.r+2*P.lam)*wα P*(q.1-P.θbar)^2
        + P.r*(P.kA*P.θbar^2 + P.kB*P.θB^2/2) := by
      unfold s2 s0 wα; field_simp
    have y3 := mul_lt_mul_of_pos_left hbig hr
    have y4 : P.r*wc P = P.r*(P.kA*P.θbar^2 + P.kB*P.θB^2/2) + 2*(wα P*P.σ^2) := by
      unfold wc; linear_combination 2*hrq
    rw [y2] at y1
    linarith
  · intro R
    obtain ⟨d', hd', k'⟩ := h.zero hP R (wα P*P.σ^2/P.r) hq
    refine ⟨d', hd', fun q hq1 h1 h2 => ?_⟩
    have a := k' q hq1 h1 h2
    have b : wα P*P.σ^2/P.r ≤ wc P := by
      have : 0 ≤ P.kA*P.θbar^2 + P.kB*P.θB^2/2 := by positivity
      unfold wc; linarith
    have c : 0 ≤ wα P*(q.1-P.θbar)^2 := by positivity
    change _ ≤ wα P*(q.1-P.θbar)^2 + wc P
    linarith
  · intro R
    obtain ⟨M, k⟩ := h.inf hP R (wα P*P.σ^2/P.r) hq
    refine ⟨M, fun q hq1 h1 h2 => ?_⟩
    have a := k q hq1 h1 h2
    have b := mul_le_mul_of_nonneg_right (wα_ge hP) (sq_nonneg (q.1-P.θbar))
    have c : 0 ≤ P.kA*(q.1-2*P.θbar)^2 := by positivity
    change _ ≤ wα P*(q.1-P.θbar)^2 + wc P
    unfold wc
    linarith

end KX
#print axioms KX.WideEquilibrium.bd
