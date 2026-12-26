import G4
import G5
import S1
open MeasureTheory Filter Set Topology
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
variable {E : Prim} (G : Game E)
namespace Game
/-- a bid of the highest signal earns at most `ω`, in units of state `h` -/
def ZP (ω : ℝ) : Prop := ∀ b ∈ E.bids G.Δ, G.W .h b * (E.vh - b) ≤ ω + G.W .l b * (b - E.vl) / G.c

/-- there is a feasible bid just above -/
lemma next {p e : ℝ} (h0 : 0 ≤ p) (h : p < E.vh) (e0 : 0 < e) (hΔ : G.Δ ≤ e) :
    ∃ b ∈ E.bids G.Δ, p < b ∧ b ≤ p + e := by
  unfold Prim.bids
  split_ifs with hz
  · exact ⟨min (p + e) E.vh, ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩, lt_min (by linarith) h, min_le_left _ _⟩
  · have D0 : 0 < G.Δ := lt_of_le_of_ne G.Δ_nonneg (Ne.symm hz)
    by_cases hv : p < E.vl
    · exact ⟨min (p + e) E.vl, .inl ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩, lt_min (by linarith) hv, min_le_left _ _⟩
    · push Not at hv
      set j := ⌊(p - E.vl) / G.Δ⌋₊ with hj
      have q0 : 0 ≤ (p - E.vl) / G.Δ := div_nonneg (by linarith) D0.le
      have j1 : j * G.Δ ≤ p - E.vl := by rw [← le_div_iff₀ D0]; exact Nat.floor_le q0
      have j2 : p - E.vl < (j + 1) * G.Δ := by rw [← div_lt_iff₀ D0]; exact Nat.lt_floor_add_one _
      obtain ⟨n, hn⟩ := G.Δ_grid D0
      have jn : j + 1 ≤ n := by
        have : (j:ℝ) * G.Δ < n * G.Δ := by linarith
        have := lt_of_mul_lt_mul_right this D0.le
        exact_mod_cast this
      have jn' : ((j:ℝ) + 1) * G.Δ ≤ n * G.Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast jn) D0.le
      exact ⟨E.vl + (j + 1) * G.Δ, .inr ⟨by linarith, j + 1, by omega, by push_cast; ring⟩, by linarith, by linarith⟩

lemma Q_ratio (b) : G.Q .h b ≤ G.lam * G.Q .l b := G.ratio_le measurableSet_Ioi
lemma P_ratio (b) : G.P .h b ≤ G.lam * G.P .l b := G.ratio_le (measurableSet_singleton b)

lemma rho_low {Λ : ℝ} (h1 : 1 ≤ Λ) (hΛ : G.lam ≤ Λ) (b : ℝ) :
    G.W .l b * Real.exp (-((Λ - 1) * (G.Q .l b + G.P .l b))) ≤ G.W .h b := by
  have q0 := G.Q_nonneg .l b
  have p0 := G.P_nonneg .l b
  have hq := (G.Q_ratio b).trans (mul_le_mul_of_nonneg_right hΛ q0)
  have hp := (G.P_ratio b).trans (mul_le_mul_of_nonneg_right hΛ p0)
  have a := jj_shift (show G.P .l b ≤ Λ * G.P .l b by nlinarith)
  have b1 := jj_anti hp
  have k : jj (G.P .l b) * Real.exp (-((Λ - 1) * G.P .l b)) ≤ jj (G.P .h b) := by
    refine le_trans ?_ b1
    have := mul_le_mul_of_nonneg_left a (Real.exp_pos (-(Λ * G.P .l b))).le
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add] at this
    rw [show -(Λ * G.P .l b) + Λ * G.P .l b = 0 by ring, Real.exp_zero, one_mul,
      show -(Λ * G.P .l b) + G.P .l b = -((Λ - 1) * G.P .l b) by ring] at this
    linarith
  unfold W
  calc _ = Real.exp (-(Λ * G.Q .l b)) * (jj (G.P .l b) * Real.exp (-((Λ - 1) * G.P .l b))) := by
        rw [show -((Λ - 1) * (G.Q .l b + G.P .l b)) = -((Λ - 1) * G.Q .l b) + -((Λ - 1) * G.P .l b) by ring, Real.exp_add,
          show -(Λ * G.Q .l b) = -G.Q .l b + -((Λ - 1) * G.Q .l b) by ring, Real.exp_add]; ring
    _ ≤ Real.exp (-G.Q .h b) * jj (G.P .h b) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) k (mul_nonneg (jj_pos p0).le (Real.exp_pos _).le) (Real.exp_pos _).le

/-- zero profit just above `p` -/
theorem U_fin {Λ ω a e p : ℝ} (h1 : 1 ≤ Λ) (hΛ : G.lam ≤ Λ) (h0 : 0 ≤ p) (hp : p < E.vh) (e0 : 0 < e) (hΔ : G.Δ ≤ e)
    (hz : G.ZP ω) (hω : ω * Real.exp a ≤ e) (hω0 : 0 ≤ ω) (ha : G.Q .l p ≤ a) :
    (E.vh - p - e) * Real.exp (-((Λ - 1) * G.Q .l p)) ≤ e + (p + e - E.vl) / G.c := by
  obtain ⟨b, hb, h2, h3⟩ := G.next h0 hp e0 hΔ
  have z := hz b hb
  have w := G.W_pos .l b
  have c0 := G.c_pos
  have st := G.Q_step .l h2
  have bb := bids_sub G.Δ_nonneg hb
  have r := G.rho_low h1 hΛ b
  have r1 : G.W .l b * Real.exp (-((Λ - 1) * G.Q .l p)) ≤ G.W .h b :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left st (by linarith)))) w.le).trans r
  have r2 := mul_le_mul_of_nonneg_right r1 (sub_nonneg.2 bb.2)
  have wl : Real.exp (-a) ≤ G.W .l b := (Real.exp_le_exp.2 (by linarith)).trans (G.W_ge .l b)
  have ω1 : ω ≤ G.W .l b * e := by
    have k1 : ω = Real.exp (-a) * (ω * Real.exp a) := by
      rw [mul_left_comm, ← Real.exp_add]; simp
    rw [k1]; exact mul_le_mul wl hω (by positivity) w.le
  have k : G.W .l b * ((E.vh - b) * Real.exp (-((Λ - 1) * G.Q .l p))) ≤ G.W .l b * (e + (b - E.vl) / G.c) := by
    calc _ = G.W .l b * Real.exp (-((Λ - 1) * G.Q .l p)) * (E.vh - b) := by ring
      _ ≤ _ := r2.trans (z.trans (by rw [mul_add, mul_div_assoc]; linarith))
  have k := le_of_mul_le_mul_left k w
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (k.trans ?_)
  have := div_le_div_of_nonneg_right (show b - E.vl ≤ p + e - E.vl by linarith) c0.le
  linarith

/-- the ratio of the winning chances grows with the bid when `ḡ r < 1` -/
lemma growth {l : ℝ} (h1 : l ≤ 1) (hl : G.lam ≤ l) {b T : ℝ} (h : b < T) :
    G.W .h T * (G.W .l b * Real.exp ((1 - l) * (G.Q .l b - G.Q .l T) / 2)) ≤ G.W .h b * G.W .l T := by
  have z0 := G.P_nonneg .l T
  have mid : ∀ θ, G.m θ * (G.ν θ).real (Ioo b T) = G.Q θ b - G.Q θ T - G.P θ T := by
    intro θ
    have : (G.ν θ).real (Ioi b) = (G.ν θ).real (Ioo b T) + (G.ν θ).real (Ici T) := by
      rw [← measureReal_union (by rw [disjoint_left]; exact fun x hx hx' => absurd hx.2 (not_lt.2 hx')) measurableSet_Ici, Ioo_union_Ici_eq_Ioi h]
    have e := G.Qm_eq θ T
    unfold Q at *; rw [this, mul_add, e]; ring
  have d0 : 0 ≤ G.Q .l b - G.Q .l T - G.P .l T := by rw [← mid]; exact mul_nonneg (G.m_pos _).le measureReal_nonneg
  have dd := G.ratio_le (B := Ioo b T) measurableSet_Ioo
  rw [mid, mid] at dd
  have dd := dd.trans (mul_le_mul_of_nonneg_right hl d0)
  have Z := (G.P_ratio T).trans (mul_le_mul_of_nonneg_right hl z0)
  have w := (G.P_ratio b).trans (mul_le_mul_of_nonneg_right (hl.trans h1) (G.P_nonneg .l b))
  rw [one_mul] at w
  have j1 := jj_anti w
  have j2 := jj_half (G.P_nonneg .h T) (show G.P .h T ≤ G.P .l T by nlinarith)
  have j3 : jj (G.P .h T) ≤ Real.exp ((G.P .l T - G.P .h T) / 2) * jj (G.P .l T) := by
    have := mul_le_mul_of_nonneg_left j2 (Real.exp_pos (-(G.P .h T / 2))).le
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add] at this
    rw [show -(G.P .h T / 2) + G.P .h T / 2 = 0 by ring, Real.exp_zero, one_mul] at this
    rwa [show (G.P .l T - G.P .h T) / 2 = -(G.P .h T / 2) + G.P .l T / 2 by ring]
  have pz := (jj_pos z0).le
  have pw := (jj_pos (G.P_nonneg .l b)).le
  have ex : Real.exp (-G.Q .h T) * (Real.exp ((G.P .l T - G.P .h T) / 2) * (Real.exp (-G.Q .l b) * Real.exp ((1 - l) * (G.Q .l b - G.Q .l T) / 2)))
      ≤ Real.exp (-G.Q .h b) * Real.exp (-G.Q .l T) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (sub_nonneg.2 h1) d0]
  unfold W
  calc _ ≤ Real.exp (-G.Q .h T) * (Real.exp ((G.P .l T - G.P .h T) / 2) * jj (G.P .l T)) *
        (Real.exp (-G.Q .l b) * jj (G.P .l b) * Real.exp ((1 - l) * (G.Q .l b - G.Q .l T) / 2)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j3 (Real.exp_pos _).le) (by positivity)
    _ = (Real.exp (-G.Q .h T) * (Real.exp ((G.P .l T - G.P .h T) / 2) * (Real.exp (-G.Q .l b) * Real.exp ((1 - l) * (G.Q .l b - G.Q .l T) / 2))))
        * (jj (G.P .l b) * jj (G.P .l T)) := by ring
    _ ≤ (Real.exp (-G.Q .h b) * Real.exp (-G.Q .l T)) * (jj (G.P .h b) * jj (G.P .l T)) :=
        mul_le_mul ex (mul_le_mul_of_nonneg_right j1 pz) (mul_nonneg pw pz) (by positivity)
    _ = _ := by ring

/-- **pooling**: when `ḡ r < 1`, a feasible bid that is not surely beaten in state `h` is almost surely enough in state `l` -/
theorem pool {ε l : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (hl : l < 1) : ∃ ω > 0, ∀ G : Game E, G.ZP ω → G.lam ≤ l →
    ∀ b ∈ E.bids G.Δ, ε ≤ Real.exp (-(G.Q .h b + G.P .h b)) → 1 - ε < Real.exp (-G.Q .l b) := by
  have r1 := E.ρ_pos .l
  have r2 := E.ρ_pos .h
  have v := sub_pos.2 E.v_lt
  set a := -Real.log (1 - ε) with ha
  have a0 : 0 < a := by rw [ha, neg_pos]; exact Real.log_neg (by linarith) (by linarith)
  set H := Real.exp ((1 - l) * (a / 2) / 2) with hH
  have H1 : 1 < H := by rw [hH, Real.one_lt_exp_iff]; have := sub_pos.2 hl; positivity
  set g := ε * E.ρ .l * (E.vh - E.vl) / (E.ρ .h + ε * E.ρ .l) with hg
  have g0 : 0 < g := by positivity
  have i0 : 0 < 1 - 1 / H := by rw [sub_pos, div_lt_one (by linarith)]; exact H1
  refine ⟨ε * g * (1 - 1 / H) / 2, by positivity, fun G hz hlam b hb hh => ?_⟩
  by_contra hc
  push Not at hc
  have Qa : a ≤ G.Q .l b := by
    have := Real.log_le_log (Real.exp_pos _) hc
    rw [Real.log_exp] at this; linarith
  obtain ⟨x, hx, hT, q1, _⟩ := G.quantile .l (a := a/2) (s := a/2) (p := b) (by linarith) (by linarith) (by linarith) le_rfl
  set T := G.β x
  have bb := bids_sub G.Δ_nonneg hb
  have tb := G.β_mem hx
  have ir := G.ir hx
  have gr := G.growth hl.le hlam hT
  have wT := G.W_pos .l T
  have wT' := G.W_pos .h T
  have wb := G.W_pos .l b
  have wb' := G.W_pos .h b
  have c0 := G.c_pos
  have gr' : G.W .h T * (G.W .l b * H) ≤ G.W .h b * G.W .l T := by
    refine le_trans ?_ gr
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) wb.le) wT'.le
    have := mul_le_mul_of_nonneg_left (show a/2 ≤ G.Q .l b - G.Q .l T by linarith) (sub_nonneg.2 hl.le); linarith
  have key : H * (G.W .l b * (b - E.vl) / G.c) ≤ G.W .h b * (E.vh - b) := by
    rcases le_total b E.vl with hv | hv
    · have : G.W .l b * (b - E.vl) / G.c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos wb.le (by linarith)) c0.le
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ H) this
      have := mul_nonneg wb'.le (sub_nonneg.2 bb.2); linarith
    · rw [← mul_div_assoc, div_le_iff₀ c0]
      refine le_of_mul_le_mul_left ?_ wT
      calc G.W .l T * (H * (G.W .l b * (b - E.vl))) = H * G.W .l b * (G.W .l T * (b - E.vl)) := by ring
        _ ≤ H * G.W .l b * (G.W .l T * (T - E.vl)) := by gcongr
        _ ≤ H * G.W .l b * (G.c * (G.W .h T * (E.vh - T))) := mul_le_mul_of_nonneg_left ir (by positivity)
        _ = G.c * (E.vh - T) * (G.W .h T * (G.W .l b * H)) := by ring
        _ ≤ G.c * (E.vh - T) * (G.W .h b * G.W .l T) := mul_le_mul_of_nonneg_left gr' (mul_nonneg c0.le (by linarith [tb.2]))
        _ ≤ G.c * (E.vh - b) * (G.W .h b * G.W .l T) := by gcongr
        _ = _ := by ring
  have z := hz b hb
  have g1 : g ≤ E.vh - b := by
    rw [hg, div_le_iff₀ (by positivity)]
    rcases le_total b E.vl with hv | hv
    · nlinarith [mul_nonneg (mul_pos e0 r1).le (sub_nonneg.2 hv)]
    · have ia := G.ir_above b
      have a1 : E.ρ .l * ((b - E.vl) * ε) ≤ E.ρ .l * ((b - E.vl) * (1 - Real.exp (-G.Q .l b))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) r1.le
      have a2 : E.ρ .h * ((E.vh - b) * (1 - Real.exp (-G.Q .h b))) ≤ E.ρ .h * ((E.vh - b) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-G.Q .h b)]) (by linarith [bb.2])) r2.le
      nlinarith
  have w1 : ε ≤ G.W .h b := hh.trans (G.W_ge .h b)
  have w2 : ε * g ≤ G.W .h b * (E.vh - b) := mul_le_mul w1 g1 g0.le wb'.le
  have k1 : G.W .l b * (b - E.vl) / G.c ≤ 1 / H * (G.W .h b * (E.vh - b)) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]; linarith
  have k2 := mul_le_mul_of_nonneg_right w2 i0.le
  have : 0 < ε * g * (1 - 1 / H) := by positivity
  nlinarith

set_option maxHeartbeats 1600000 in
/-- an atom that wins would be overbid -/
theorem atom_fin {ω a e η ε δ : ℝ} (h1 : 1 ≤ G.lam) (e0 : 0 < e) (hΔ : G.Δ ≤ e) (hz : G.ZP ω) (hω : ω * Real.exp a ≤ e) (hω0 : 0 ≤ ω)
    {x : ℝ} (hx : x ∈ Icc E.lo E.hi) (hv : E.vl ≤ G.β x) (ha : G.Q .l (G.β x) ≤ a) (hP : ε ≤ G.P .l (G.β x)) (ε0 : 0 < ε)
    (hη : 1 - Real.exp (-(G.lam * G.P .l (G.β x))) ≤ G.lam * ((1 - η) * (1 - Real.exp (-G.P .l (G.β x))))) (η1 : 0 < η)
    (hδ : (G.lam - δ) * G.Q .l (G.β x) ≤ G.Q .h (G.β x)) (δ0 : 0 ≤ δ) (hδ' : Real.exp (δ * a) * (1 - η) ≤ 1 - η / 2) (η2 : η < 1) :
    η / 2 * Real.exp (-((G.lam - 1) * a)) * (E.vh - E.vl) ≤ e * (2 + 1 / G.c) * (1 + G.c) := by
  set T := G.β x
  have c0 := G.c_pos
  have r1 := E.ρ_pos .l
  have q0 := G.Q_nonneg .l T
  have tb := G.β_mem hx
  have ir := G.ir hx
  have v := E.v_lt
  have Tv : T < E.vh := by
    rcases tb.2.lt_or_eq with h | h
    · exact h
    · exfalso; change G.W .l T * (T - E.vl) ≤ G.c * (G.W .h T * (E.vh - T)) at ir
      rw [show T = E.vh from h, sub_self, mul_zero, mul_zero] at ir
      have := mul_pos (G.W_pos .l E.vh) (sub_pos.2 v); linarith
  have u := G.U_fin h1 le_rfl (E.vl_nonneg.trans hv) Tv e0 hΔ hz hω hω0 ha
  set E1 := Real.exp (-((G.lam - 1) * G.Q .l T)) with hE1
  have E10 : 0 < E1 := Real.exp_pos _
  have E11 : E1 ≤ 1 := by rw [hE1, Real.exp_le_one_iff]; nlinarith
  have at1 := G.ir_atom T
  rw [G.P_W, G.P_W] at at1
  have m0 : 0 < 1 - Real.exp (-G.P .l T) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have ph : 1 - Real.exp (-G.P .h T) ≤ G.lam * ((1 - η) * (1 - Real.exp (-G.P .l T))) := by
    refine le_trans ?_ hη
    have := Real.exp_le_exp.2 (neg_le_neg (G.P_ratio T)); linarith
  have key : T - E.vl ≤ G.c * ((1 - η / 2) * E1) * (E.vh - T) := by
    have t0 : 0 ≤ E.vh - T := by linarith
    have a2 : E.ρ .l * ((T - E.vl) * (Real.exp (-G.Q .l T) * (1 - Real.exp (-G.P .l T))))
        ≤ E.ρ .h * ((E.vh - T) * (Real.exp (-G.Q .h T) * (G.lam * ((1 - η) * (1 - Real.exp (-G.P .l T)))))) :=
      at1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ph (Real.exp_pos _).le) t0) (E.ρ_pos .h).le)
    have ho : E.ρ .h = E.ρ .l * E.odds := by unfold Prim.odds; field_simp
    have a3 : (E.ρ .l * (1 - Real.exp (-G.P .l T)) * Real.exp (-G.Q .l T)) * (T - E.vl)
        ≤ (E.ρ .l * (1 - Real.exp (-G.P .l T)) * Real.exp (-G.Q .l T)) * (G.c * ((1 - η) * Real.exp (G.Q .l T - G.Q .h T)) * (E.vh - T)) := by
      have : Real.exp (-G.Q .h T) = Real.exp (-G.Q .l T) * Real.exp (G.Q .l T - G.Q .h T) := by rw [← Real.exp_add]; congr 1; ring
      rw [this, ho] at a2; unfold c; linarith
    have a4 := le_of_mul_le_mul_left a3 (by positivity)
    refine a4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ c0.le) t0)
    have : Real.exp (G.Q .l T - G.Q .h T) ≤ Real.exp (δ * a) * E1 := by
      rw [hE1, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left ha δ0]
    calc (1 - η) * Real.exp (G.Q .l T - G.Q .h T) ≤ (1 - η) * (Real.exp (δ * a) * E1) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = Real.exp (δ * a) * (1 - η) * E1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ' E10.le
  have t0 : 0 < E.vh - T := by linarith
  have low : E.vh - E.vl ≤ (1 + G.c) * (E.vh - T) := by
    have : G.c * ((1 - η / 2) * E1) * (E.vh - T) ≤ G.c * 1 * (E.vh - T) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ c0.le) t0.le
      nlinarith
    linarith
  have key2 : (T - E.vl) / G.c ≤ (1 - η / 2) * E1 * (E.vh - T) := by
    rw [div_le_iff₀ c0]; linarith
  have u2 : η / 2 * E1 * (E.vh - T) ≤ e * (2 + 1 / G.c) := by
    have : (T + e - E.vl) / G.c = (T - E.vl) / G.c + e * (1 / G.c) := by ring
    rw [this] at u
    nlinarith [mul_le_mul_of_nonneg_left E11 e0.le]
  have E2 : Real.exp (-((G.lam - 1) * a)) ≤ E1 := Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 h1)])
  calc _ ≤ η / 2 * E1 * ((1 + G.c) * (E.vh - T)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left E2 (by linarith)) low (by linarith) (by positivity)
    _ = (1 + G.c) * (η / 2 * E1 * (E.vh - T)) := by ring
    _ ≤ (1 + G.c) * (e * (2 + 1 / G.c)) := mul_le_mul_of_nonneg_left u2 (by linarith)
    _ = _ := by ring
end Game
end LW
