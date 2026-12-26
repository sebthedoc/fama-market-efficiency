import MV.T2Eq

/-!
Theorem 1 of T3.md, part 1: what every linear equilibrium satisfies, for any number of rounds.
The proofs up to `mu_h_cancel` are copied from `Main.lean`, unchanged, for the same structure
`MVT2.LinearEquilibrium`. `chain_c` and `chain_rec` are the two equations of the chain (T3.md, Lemma 0,
the direction from an equilibrium), squared, so that no square root occurs.
-/

open Finset Real Filter Topology

noncomputable section

namespace MVT2

variable {T : ℕ} {τθ τu τε ρ μ γ : ℝ}

/-- `x_t = λ_t A_t`. -/
def xOf (E : LinearEquilibrium T τθ τu τε ρ μ γ) (t : ℕ) : ℝ := E.lam t * E.A t

/-- `c_t = (1 - μ) λ_t a_t`. -/
def cOf (E : LinearEquilibrium T τθ τu τε ρ μ γ) (t : ℕ) : ℝ := (1 - μ) * E.lam t * E.a t

/-- `q_t = μ λ_t h_t`. -/
def qOf (E : LinearEquilibrium T τθ τu τε ρ μ γ) (t : ℕ) : ℝ := μ * E.lam t * E.h t

/-- `e_t = τ_ε/τ_{t-1}`. -/
def eAt (E : LinearEquilibrium T τθ τu τε ρ μ γ) (t : ℕ) : ℝ := τε / E.τ (t - 1)

/-- `N_t² = (1-μ)² τ_ε² τ_u/(ρ² τ_{t-1})`. -/
def MOf (E : LinearEquilibrium T τθ τu τε ρ μ γ) (t : ℕ) : ℝ :=
  (1 - μ) ^ 2 * τε ^ 2 * τu / (ρ ^ 2 * E.τ (t - 1))

namespace LinearEquilibrium

lemma τ_pos (E : LinearEquilibrium T τθ τu τε ρ μ γ) :
    ∀ t ≤ T, 0 < E.τ t := by
  intro t ht
  induction t with
  | zero => rw [E.hτ0]; exact E.hτθ
  | succ k ih =>
    have h1 := E.hτ_rec (k + 1) (Nat.succ_pos k) ht
    have h2 : 0 < E.τ k := ih (Nat.le_of_succ_le ht)
    have h3 : 0 ≤ τu * (E.A (k + 1)) ^ 2 := mul_nonneg E.hτu.le (sq_nonneg _)
    simp only [Nat.add_sub_cancel] at h1
    linarith

lemma τ_mono (E : LinearEquilibrium T τθ τu τε ρ μ γ) :
    ∀ {s t}, s ≤ t → t ≤ T → E.τ s ≤ E.τ t := by
  intro s t hst ht
  induction t with
  | zero =>
    have : s = 0 := Nat.eq_zero_of_le_zero hst
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hk : E.τ s ≤ E.τ k := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le ht)
      have hrec := E.hτ_rec (k + 1) (Nat.succ_pos k) ht
      have hnn : 0 ≤ τu * (E.A (k + 1)) ^ 2 := mul_nonneg E.hτu.le (sq_nonneg _)
      simp only [Nat.add_sub_cancel] at hrec
      linarith

/-- Corollary (p. 30), part 1: `0 < a_t ≤ τε / ρ` directly from `ha_eq` and `τ_mono`. -/
lemma ha_pos_le (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < E.a t ∧ E.a t ≤ τε / ρ := by
  have hτt : 0 < E.τ t := E.τ_pos t htT
  have hτp : 0 < E.τ (t - 1) := E.τ_pos (t - 1) (Nat.le_trans (Nat.sub_le t 1) htT)
  have hdiff_nn : 0 ≤ (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹ := by
    have hle : E.τ (t - 1) ≤ E.τ t := E.τ_mono (Nat.sub_le t 1) htT
    exact sub_nonneg.mpr (inv_anti₀ hτp hle)
  have hbase_pos : 0 < τε⁻¹ := inv_pos.mpr E.hτε
  have hinner_ge : τε⁻¹ ≤ τε⁻¹ + (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹ := by linarith
  have hinner_pos : 0 < τε⁻¹ + (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹ := lt_of_lt_of_le hbase_pos hinner_ge
  rw [E.ha_eq t ht1 htT]
  constructor
  · exact inv_pos.mpr (mul_pos E.hρ hinner_pos)
  · have hρ_le : ρ * τε⁻¹ ≤ ρ * (τε⁻¹ + (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹) :=
      mul_le_mul_of_nonneg_left hinner_ge E.hρ.le
    calc (ρ * (τε⁻¹ + (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹))⁻¹
        ≤ (ρ * τε⁻¹)⁻¹ := inv_anti₀ (mul_pos E.hρ hbase_pos) hρ_le
      _ = τε / ρ := by field_simp [E.hρ.ne', E.hτε.ne']

/-- **Corollary (Vives 2009, Ch. 9, p. 30; MV2001 Cor. 1, p. 228):**
All equilibrium inequalities proved from the raw Proposition 9.3 equations and `hSOC` alone,
by backward induction on `h_t ≥ 0` starting from `h_T = 0`. -/
lemma corollary_step (E : LinearEquilibrium T τθ τu τε ρ μ γ) :
    ∀ k : ℕ, k ≤ T - 1 →
      let t := T - k
      0 ≤ E.h t ∧ 0 < E.lam t ∧ 0 < E.A t ∧
      0 < xOf E t ∧ xOf E t < 1 ∧ cOf E t < 1 ∧
      (t < T → 0 < qOf E t ∧ qOf E t < γ ^ (T - t) / (1 - γ ^ (T - t))) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    have ht1 : 1 ≤ T := E.hT
    have hT0 : E.h T = 0 := E.hh_T
    have hsocT := E.hSOC T ht1 le_rfl
    simp only [Nat.sub_self, pow_zero, sub_self, zero_mul, sub_zero, mul_one] at hsocT
    have hlamT : 0 < E.lam T := by nlinarith [E.hμ_pos]
    have hτT : 0 < E.τ T := E.τ_pos T le_rfl
    have hτp : 0 < E.τ (T - 1) := E.τ_pos (T - 1) (Nat.sub_le T 1)
    have hAT : 0 < E.A T := by
      have h := E.hlameq T ht1 le_rfl
      rw [h] at hlamT
      exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hτT).mp hlamT) E.hτu.le
    have hxT_lt : xOf E T < 1 := by
      have hrec := E.hτ_rec T ht1 le_rfl
      have hx : xOf E T = τu * (E.A T) ^ 2 / E.τ T := by
        unfold xOf; rw [E.hlameq T ht1 le_rfl]; ring
      rw [hx, div_lt_one hτT]; linarith
    have hxT_pos : 0 < xOf E T := mul_pos hlamT hAT
    have hcT_lt : cOf E T < 1 := by
      have hxT_eq : xOf E T = (1 + cOf E T) / 2 := by
        unfold xOf cOf; rw [E.hA_eq T ht1 le_rfl]; linarith [E.hα_T]
      linarith
    exact ⟨by linarith, hlamT, hAT, hxT_pos, hxT_lt, hcT_lt, fun h => (lt_irrefl T h).elim⟩
  | succ k ih =>
    intro hk_le
    have hprev := ih (by omega)
    set s := T - k with hs_def
    set t := T - (k + 1) with ht_def
    have ht_eq_sm1 : t = s - 1 := by omega
    have hs2 : 2 ≤ s := by omega
    have hs1 : 1 ≤ s := by omega
    have hsT : s ≤ T := by omega
    have ht1 : 1 ≤ t := by omega
    have ht_lt_T : t < T := by omega
    have htT : t ≤ T := le_of_lt ht_lt_T
    obtain ⟨hhs_nn, hlams, hAs, hxs_pos, hxs_lt, hcs_lt, hqs_opt⟩ := hprev
    have hht_pos : 0 < E.h t := by
      have h1xs : 0 < 1 - xOf E s := sub_pos.mpr hxs_lt
      have h1cs : 0 < 1 - cOf E s := sub_pos.mpr hcs_lt
      have hgs_pos : 0 < γ ^ (T - s) := pow_pos E.hγ_pos (T - s)
      have hbrack : γ ^ (T - s) * (xOf E s - cOf E s) +
          (1 - γ ^ (T - s)) * (1 - xOf E s) * qOf E s =
          γ ^ (T - s) * (1 - cOf E s) / 2 := by
        rcases Nat.eq_or_lt_of_le hsT with hseq | hslt
        · have hsub : T - s = 0 := by omega
          rw [hsub, pow_zero, sub_self, zero_mul, zero_mul, add_zero, one_mul, one_mul]
          have hA := E.hA_eq s hs1 hsT
          have hαT : 2 * μ * E.α s * E.lam s = 1 - (1 - μ) * E.lam s * E.a s := by
            rw [hseq]; exact E.hα_T
          have : xOf E s = (1 + cOf E s) / 2 := by unfold xOf cOf; rw [hA]; linarith
          linarith
        · obtain ⟨hqs_pos, hqs_lt⟩ := hqs_opt hslt
          have h1gs : 0 < 1 - γ ^ (T - s) :=
            sub_pos.mpr (pow_lt_one₀ E.hγ_pos.le E.hγ_lt (Nat.sub_ne_zero_of_lt hslt))
          have hDs : 0 < γ ^ (T - s) - (1 - γ ^ (T - s)) * qOf E s := by
            have := (lt_div_iff₀ h1gs).mp hqs_lt; linarith
          have hxc : xOf E s - cOf E s =
              (1 - cOf E s) / 2 * ((γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * qOf E s) /
                (γ ^ (T - s) - (1 - γ ^ (T - s)) * qOf E s)) := by
            have hα := E.hα_lt s hs1 hslt
            have hA := E.hA_eq s hs1 hsT
            have hsub : xOf E s - cOf E s = μ * E.lam s * E.α s := by
              unfold xOf cOf; rw [hA]; ring
            rw [hsub, hα]; unfold cOf qOf
            have h1 : μ * E.lam s / (2 * μ * E.lam s) = 1 / 2 := by
              field_simp [E.hμ_pos.ne', hlams.ne']
            calc μ * E.lam s *
                ((1 - (1 - μ) * E.lam s * E.a s) / (2 * μ * E.lam s) *
                  ((γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * μ * E.lam s * E.h s) /
                   (γ ^ (T - s) - (1 - γ ^ (T - s)) * μ * E.lam s * E.h s)))
                = (μ * E.lam s / (2 * μ * E.lam s)) * (1 - (1 - μ) * E.lam s * E.a s) *
                  ((γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * μ * E.lam s * E.h s) /
                   (γ ^ (T - s) - (1 - γ ^ (T - s)) * μ * E.lam s * E.h s)) := by ring
              _ = (1 - (1 - μ) * E.lam s * E.a s) / 2 *
                  ((γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * μ * E.lam s * E.h s) /
                   (γ ^ (T - s) - (1 - γ ^ (T - s)) * μ * E.lam s * E.h s)) := by rw [h1]; ring
              _ = (1 - (1 - μ) * E.lam s * E.a s) / 2 *
                  ((γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * (μ * E.lam s * E.h s)) /
                   (γ ^ (T - s) - (1 - γ ^ (T - s)) * (μ * E.lam s * E.h s))) := by ring
          have hq_eq : (1 - γ ^ (T - s)) * qOf E s =
              γ ^ (T - s) * (1 - 2 * xOf E s + cOf E s) / (2 * (1 - xOf E s)) := by
            have h1 : (xOf E s - cOf E s) * (2 * (γ ^ (T - s) - (1 - γ ^ (T - s)) * qOf E s)) =
                (1 - cOf E s) * (γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * qOf E s) := by
              have := congrArg (fun u => u * (2 * (γ ^ (T - s) - (1 - γ ^ (T - s)) * qOf E s))) hxc
              field_simp [hDs.ne'] at this; linarith
            field_simp [h1xs.ne']; linarith
          have hmul : (1 - γ ^ (T - s)) * (1 - xOf E s) * qOf E s =
              γ ^ (T - s) * (1 - 2 * xOf E s + cOf E s) / 2 := by
            calc (1 - γ ^ (T - s)) * (1 - xOf E s) * qOf E s
                = (1 - xOf E s) * ((1 - γ ^ (T - s)) * qOf E s) := by ring
              _ = (1 - xOf E s) * (γ ^ (T - s) * (1 - 2 * xOf E s + cOf E s) / (2 * (1 - xOf E s))) := by
                  rw [hq_eq]
              _ = γ ^ (T - s) * (1 - 2 * xOf E s + cOf E s) / 2 := by field_simp [h1xs.ne']
          rw [hmul]; ring
      have hμh : μ * E.h t = γ ^ (T - s) / (2 * E.lam s) * (1 - xOf E s) * (1 - cOf E s) := by
        rw [ht_eq_sm1, E.hh_rec s hs2 hsT]
        have hfac : μ * ((1 - E.lam s * E.A s) *
            (γ ^ (T - s) * E.α s + (1 - γ ^ (T - s)) * E.h s * (1 - E.lam s * E.A s))) =
            (1 - xOf E s) / E.lam s *
              (γ ^ (T - s) * (xOf E s - cOf E s) + (1 - γ ^ (T - s)) * (1 - xOf E s) * qOf E s) := by
          unfold xOf cOf qOf; rw [E.hA_eq s hs1 hsT]; field_simp [hlams.ne']; ring
        rw [hfac, hbrack]; field_simp [hlams.ne']
      have hrhs_pos : 0 < γ ^ (T - s) / (2 * E.lam s) * (1 - xOf E s) * (1 - cOf E s) := by positivity
      rw [← hμh] at hrhs_pos
      exact pos_of_mul_pos_right hrhs_pos E.hμ_pos.le
    have hgt_pos : 0 < γ ^ (T - t) := pow_pos E.hγ_pos (T - t)
    have h1gt_pos : 0 < 1 - γ ^ (T - t) :=
      sub_pos.mpr (pow_lt_one₀ E.hγ_pos.le E.hγ_lt (Nat.sub_ne_zero_of_lt ht_lt_T))
    have hsoct := E.hSOC t ht1 htT
    have hlamt : 0 < E.lam t := by
      by_contra hle
      push Not at hle
      have hq_np : μ * E.lam t * E.h t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos E.hμ_pos.le hle) hht_pos.le
      have hDt_pos : 0 < γ ^ (T - t) - (1 - γ ^ (T - t)) * (μ * E.lam t * E.h t) := by
        have := mul_nonpos_of_nonneg_of_nonpos h1gt_pos.le hq_np; linarith
      have : E.lam t * μ * (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) ≤ 0 := by
        have h1 : E.lam t * μ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle E.hμ_pos.le
        have h2 : 0 < γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t := by
          convert hDt_pos using 1; ring
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2.le
      linarith
    have hDt_pos : 0 < γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t := by
      have h1 : 0 < E.lam t * μ := mul_pos hlamt E.hμ_pos
      have : 0 < γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t :=
        pos_of_mul_pos_right hsoct h1.le
      unfold qOf; convert this using 1; ring
    have hqt_pos : 0 < qOf E t := mul_pos (mul_pos E.hμ_pos hlamt) hht_pos
    have hqt_lt : qOf E t < γ ^ (T - t) / (1 - γ ^ (T - t)) := by
      rw [lt_div_iff₀ h1gt_pos]; linarith
    have hτt : 0 < E.τ t := E.τ_pos t htT
    have hτp : 0 < E.τ (t - 1) := E.τ_pos (t - 1) (Nat.le_trans (Nat.sub_le t 1) htT)
    have hAt : 0 < E.A t := by
      have h := E.hlameq t ht1 htT
      rw [h] at hlamt
      exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hτt).mp hlamt) E.hτu.le
    have hxt_pos : 0 < xOf E t := mul_pos hlamt hAt
    have hxt_lt : xOf E t < 1 := by
      have hrec := E.hτ_rec t ht1 htT
      have hx : xOf E t = τu * (E.A t) ^ 2 / E.τ t := by
        unfold xOf; rw [E.hlameq t ht1 htT]; ring
      rw [hx, div_lt_one hτt]; linarith
    have hct_lt : cOf E t < 1 := by
      have h1xt : 0 < 1 - xOf E t := sub_pos.mpr hxt_lt
      have hxc : xOf E t - cOf E t =
          (1 - cOf E t) / 2 * ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * qOf E t) /
            (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t)) := by
        have hα := E.hα_lt t ht1 ht_lt_T
        have hA := E.hA_eq t ht1 htT
        have hsub : xOf E t - cOf E t = μ * E.lam t * E.α t := by
          unfold xOf cOf; rw [hA]; ring
        rw [hsub, hα]; unfold cOf qOf
        have h1 : μ * E.lam t / (2 * μ * E.lam t) = 1 / 2 := by
          field_simp [E.hμ_pos.ne', hlamt.ne']
        calc μ * E.lam t *
            ((1 - (1 - μ) * E.lam t * E.a t) / (2 * μ * E.lam t) *
              ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
               (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)))
            = (μ * E.lam t / (2 * μ * E.lam t)) * (1 - (1 - μ) * E.lam t * E.a t) *
              ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
               (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)) := by ring
          _ = (1 - (1 - μ) * E.lam t * E.a t) / 2 *
              ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
               (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)) := by rw [h1]; ring
          _ = (1 - (1 - μ) * E.lam t * E.a t) / 2 *
              ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * (μ * E.lam t * E.h t)) /
               (γ ^ (T - t) - (1 - γ ^ (T - t)) * (μ * E.lam t * E.h t))) := by ring
      have hrel : 2 * (1 - xOf E t) * (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t) =
          (1 - cOf E t) * γ ^ (T - t) := by
        have := congrArg (fun u => u * (2 * (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t))) hxc
        field_simp [hDt_pos.ne'] at this; linarith
      have hlhs : 0 < 2 * (1 - xOf E t) * (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t) := by
        positivity
      rw [hrel] at hlhs
      linarith [pos_of_mul_pos_left hlhs hgt_pos.le]
    exact ⟨hht_pos.le, hlamt, hAt, hxt_pos, hxt_lt, hct_lt, fun _ => ⟨hqt_pos, hqt_lt⟩⟩

lemma hA_pos (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < E.A t := by
  have := E.corollary_step (T - t) (by omega)
  simpa [show T - (T - t) = t by omega] using this.2.2.1

lemma ha_pos (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < E.a t := (E.ha_pos_le ht1 htT).1

lemma ha_le (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    E.a t ≤ τε / ρ := (E.ha_pos_le ht1 htT).2

lemma hSOC_q_pos (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    0 < qOf E t := by
  have := E.corollary_step (T - t) (by omega)
  rw [show T - (T - t) = t by omega] at this
  exact (this.2.2.2.2.2.2 htT).1

lemma hSOC_q_lt (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    qOf E t < γ ^ (T - t) / (1 - γ ^ (T - t)) := by
  have := E.corollary_step (T - t) (by omega)
  rw [show T - (T - t) = t by omega] at this
  exact (this.2.2.2.2.2.2 htT).2

lemma hSOC_c_lt (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    cOf E t < 1 := by
  have := E.corollary_step (T - t) (by omega)
  simpa [show T - (T - t) = t by omega] using this.2.2.2.2.2.1

lemma lampos (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < E.lam t := by
  rw [E.hlameq t ht1 htT]
  exact div_pos (mul_pos E.hτu (E.hA_pos ht1 htT)) (E.τ_pos t htT)

lemma x_mem_Ioo (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < xOf E t ∧ xOf E t < 1 := by
  have hτt : 0 < E.τ t := E.τ_pos t htT
  have hτp : 0 < E.τ (t - 1) := E.τ_pos (t - 1) (Nat.le_trans (Nat.sub_le t 1) htT)
  have hrec := E.hτ_rec t ht1 htT
  have hx : xOf E t = τu * (E.A t) ^ 2 / E.τ t := by
    unfold xOf; rw [E.hlameq t ht1 htT]; ring
  rw [hx]
  constructor
  · exact div_pos (mul_pos E.hτu (sq_pos_of_pos (E.hA_pos ht1 htT))) hτt
  · rw [div_lt_one hτt]; linarith

lemma c_nonneg (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 ≤ cOf E t := by
  unfold cOf
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr E.hμ_le) (E.lampos ht1 htT).le) (E.ha_pos ht1 htT).le

/-- Lemma 1(1a): at `t = T`, `x_T = (1 + c_T) / 2`. -/
lemma x_T_eq (E : LinearEquilibrium T τθ τu τε ρ μ γ) :
    xOf E T = (1 + cOf E T) / 2 := by
  have hT1 : 1 ≤ T := E.hT
  have hA := E.hA_eq T hT1 le_rfl
  have hα := E.hα_T
  unfold xOf cOf
  rw [hA]
  linarith

/-- Lemma 1(1b): for `1 ≤ t < T`, `(1 - γ_t) q_t = γ_t (1 - 2 x_t + c_t) / (2 (1 - x_t))`
and `1 - 2 x_t + c_t > 0`. -/
lemma q_eq_of_lt (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    (1 - γ ^ (T - t)) * qOf E t =
      γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / (2 * (1 - xOf E t)) ∧
    0 < 1 - 2 * xOf E t + cOf E t := by
  have htle : t ≤ T := le_of_lt htT
  have hgp : 0 < γ ^ (T - t) := pow_pos E.hγ_pos (T - t)
  have hglt : γ ^ (T - t) < 1 := pow_lt_one₀ E.hγ_pos.le E.hγ_lt (Nat.sub_ne_zero_of_lt htT)
  have h1g : 0 < 1 - γ ^ (T - t) := sub_pos.mpr hglt
  have hqp : 0 < qOf E t := E.hSOC_q_pos ht1 htT
  have hqlt : qOf E t < γ ^ (T - t) / (1 - γ ^ (T - t)) := E.hSOC_q_lt ht1 htT
  have hD : 0 < γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t := by
    have := (lt_div_iff₀ h1g).mp hqlt
    linarith
  have hlamp := E.lampos ht1 htle
  have h1x : 0 < 1 - xOf E t := sub_pos.mpr (E.x_mem_Ioo ht1 htle).2
  have hxc : xOf E t - cOf E t =
      (1 - cOf E t) / 2 * ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * qOf E t) /
        (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t)) := by
    have hα := E.hα_lt t ht1 htT
    have hA := E.hA_eq t ht1 htle
    have hμlam : 2 * μ * E.lam t ≠ 0 := by have := E.hμ_pos; positivity
    have hsub : xOf E t - cOf E t = μ * E.lam t * E.α t := by
      unfold xOf cOf; rw [hA]; ring
    rw [hsub, hα]
    unfold cOf qOf
    have hμ : μ ≠ 0 := E.hμ_pos.ne'
    have h1 : μ * E.lam t / (2 * μ * E.lam t) = 1 / 2 := by field_simp [hμ, hlamp.ne']
    calc μ * E.lam t *
        ((1 - (1 - μ) * E.lam t * E.a t) / (2 * μ * E.lam t) *
          ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
           (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)))
        = (μ * E.lam t / (2 * μ * E.lam t)) * (1 - (1 - μ) * E.lam t * E.a t) *
          ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
           (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)) := by ring
      _ = (1 - (1 - μ) * E.lam t * E.a t) / 2 *
          ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
           (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)) := by rw [h1]; ring
      _ = (1 - (1 - μ) * E.lam t * E.a t) / 2 *
          ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * (μ * E.lam t * E.h t)) /
           (γ ^ (T - t) - (1 - γ ^ (T - t)) * (μ * E.lam t * E.h t))) := by ring
  have hq_eq : (1 - γ ^ (T - t)) * qOf E t =
      γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / (2 * (1 - xOf E t)) := by
    have h1 : (xOf E t - cOf E t) * (2 * (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t)) =
        (1 - cOf E t) * (γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * qOf E t) := by
      have := congrArg (fun u => u * (2 * (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t))) hxc
      field_simp [hD.ne'] at this
      linarith
    have h2 : (1 - γ ^ (T - t)) * qOf E t * (2 * (1 - xOf E t)) =
        γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) := by linarith
    field_simp [h1x.ne']
    linarith
  have hpos_num : 0 < 1 - 2 * xOf E t + cOf E t := by
    have hlhs : 0 < (1 - γ ^ (T - t)) * qOf E t := mul_pos h1g hqp
    rw [hq_eq, div_pos_iff_of_pos_right (by linarith : 0 < 2 * (1 - xOf E t))] at hlhs
    exact pos_of_mul_pos_right hlhs hgp.le
  exact ⟨hq_eq, hpos_num⟩

/-- Lemma 1(2): exact cancellation of `x_t` in `μ h_{t-1} = (γ_t / (2 lamt)) (1 - x_t) (1 - c_t)`. -/
lemma mu_h_cancel (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht2 : 2 ≤ t) (htT : t ≤ T) :
    μ * E.h (t - 1) =
      γ ^ (T - t) / (2 * E.lam t) * (1 - xOf E t) * (1 - cOf E t) := by
  have ht1 : 1 ≤ t := by omega
  have hlamp := E.lampos ht1 htT
  have hrec := E.hh_rec t ht2 htT
  have hA := E.hA_eq t ht1 htT
  have hbracket : γ ^ (T - t) * (xOf E t - cOf E t) +
      (1 - γ ^ (T - t)) * (1 - xOf E t) * qOf E t =
      γ ^ (T - t) * (1 - cOf E t) / 2 := by
    rcases Nat.eq_or_lt_of_le htT with rfl | hlt
    · simp only [Nat.sub_self, pow_zero, sub_self, zero_mul, add_zero, one_mul]
      have hxT := E.x_T_eq
      linarith
    · have hq := (E.q_eq_of_lt ht1 hlt).1
      have h1x : 1 - xOf E t ≠ 0 := (sub_pos.mpr (E.x_mem_Ioo ht1 htT).2).ne'
      have hmul : (1 - γ ^ (T - t)) * (1 - xOf E t) * qOf E t =
          γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / 2 := by
        calc (1 - γ ^ (T - t)) * (1 - xOf E t) * qOf E t
            = (1 - xOf E t) * ((1 - γ ^ (T - t)) * qOf E t) := by ring
          _ = (1 - xOf E t) * (γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / (2 * (1 - xOf E t))) := by
              rw [hq]
          _ = γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / 2 := by field_simp [h1x]
      rw [hmul]; ring
  rw [hrec]
  have hfactor : μ * ((1 - E.lam t * E.A t) *
      (γ ^ (T - t) * E.α t + (1 - γ ^ (T - t)) * E.h t * (1 - E.lam t * E.A t))) =
      (1 - xOf E t) / E.lam t *
        (γ ^ (T - t) * (xOf E t - cOf E t) + (1 - γ ^ (T - t)) * (1 - xOf E t) * qOf E t) := by
    unfold xOf cOf qOf
    rw [hA]
    field_simp [hlamp.ne']
    ring
  rw [hfactor, hbracket]
  field_simp [hlamp.ne']

lemma one_sub_x (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    1 - xOf E t = E.τ (t - 1) / E.τ t := by
  have hτt := E.τ_pos t htT
  have hrec := E.hτ_rec t ht1 htT
  unfold xOf
  rw [E.hlameq t ht1 htT]
  field_simp
  linarith

lemma lam_sq_eq (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (E.lam t) ^ 2 = τu * xOf E t / E.τ t := by
  have hτt := E.τ_pos t htT
  unfold xOf
  rw [E.hlameq t ht1 htT]
  field_simp

/-- `e_{t+1} = e_t (1 - x_t)`. -/
lemma e_succ (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    eAt E (t + 1) = eAt E t * (1 - xOf E t) := by
  have hτt := E.τ_pos t htT
  have hτp := E.τ_pos (t - 1) (by omega)
  rw [E.one_sub_x ht1 htT]
  unfold eAt
  rw [Nat.add_sub_cancel]
  field_simp

/-- `N_{t+1}² = N_t² (1 - x_t)`. -/
lemma M_succ (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    MOf E (t + 1) = MOf E t * (1 - xOf E t) := by
  have hτt := E.τ_pos t htT
  have hτp := E.τ_pos (t - 1) (by omega)
  have hρ := E.hρ
  rw [E.one_sub_x ht1 htT]
  unfold MOf
  rw [Nat.add_sub_cancel]
  field_simp

/-- `c_t (1 + e_t x_t) = N_t √(x_t (1 - x_t))`, squared. -/
lemma chain_c (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (cOf E t) ^ 2 * (1 + eAt E t * xOf E t) ^ 2 = MOf E t * (xOf E t * (1 - xOf E t)) := by
  have hτt := E.τ_pos t htT
  have hτp := E.τ_pos (t - 1) (by omega)
  have hρ := E.hρ
  have hε := E.hτε
  have hs := E.one_sub_x ht1 htT
  have hx := (E.x_mem_Ioo ht1 htT).1
  have he : 0 < 1 + eAt E t * xOf E t := by unfold eAt; positivity
  have ha : E.a t * (1 + eAt E t * xOf E t) = τε / ρ := by
    have h1 : ρ * (τε⁻¹ + (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹) = ρ / τε * (1 + eAt E t * xOf E t) := by
      have h2 : xOf E t = 1 - E.τ (t - 1) / E.τ t := by linarith
      rw [h2]; unfold eAt; field_simp; ring
    rw [E.ha_eq t ht1 htT, h1]
    field_simp
  calc (cOf E t) ^ 2 * (1 + eAt E t * xOf E t) ^ 2
      = (1 - μ) ^ 2 * (E.lam t) ^ 2 * (E.a t * (1 + eAt E t * xOf E t)) ^ 2 := by unfold cOf; ring
    _ = _ := by rw [ha, E.lam_sq_eq ht1 htT, hs]; unfold MOf; field_simp

/-- `L_t = g_t φ_{t+1}`, squared and without denominators. -/
lemma chain_rec (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    xOf E t * (1 - xOf E t) ^ 2 * (1 - xOf E (t + 1)) * (1 - cOf E (t + 1)) ^ 2
        * (1 - γ ^ (T - t)) ^ 2
      = γ ^ 2 * xOf E (t + 1) * (1 - 2 * xOf E t + cOf E t) ^ 2 := by
  have hq := (E.q_eq_of_lt ht1 htT).1
  have hh := E.mu_h_cancel (t := t + 1) (by omega) htT
  rw [Nat.add_sub_cancel] at hh
  have hl := E.lampos ht1 htT.le
  have hl' := E.lampos (t := t + 1) (by omega) htT
  have hs : 0 < 1 - xOf E t := sub_pos.mpr (E.x_mem_Ioo ht1 htT.le).2
  have hs' : 0 < 1 - xOf E (t + 1) := sub_pos.mpr (E.x_mem_Ioo (by omega) htT).2
  have hx' := (E.x_mem_Ioo (t := t + 1) (by omega) htT).1
  have hγ := E.hγ_pos
  have hP : 0 < γ ^ (T - (t + 1)) := pow_pos hγ _
  have hpow : γ ^ (T - t) = γ ^ (T - (t + 1)) * γ := by
    rw [← pow_succ]; congr 1; omega
  -- `λ_t (1-x_t)(1-γ_t)(1-x')(1-c') = λ' γ D`
  have h1 : E.lam t * (1 - xOf E t) * (1 - γ ^ (T - t)) * (1 - xOf E (t + 1)) * (1 - cOf E (t + 1))
      = E.lam (t + 1) * γ * (1 - 2 * xOf E t + cOf E t) := by
    have e1 : (1 - γ ^ (T - t)) * (E.lam t * (μ * E.h t))
        = γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / (2 * (1 - xOf E t)) := by
      rw [← hq]; unfold qOf; ring
    rw [hh, eq_div_iff (by positivity)] at e1
    apply mul_left_cancel₀ hP.ne'
    have e2 := congrArg (fun u => u * E.lam (t + 1)) e1
    have e3 : (1 - γ ^ (T - t)) * (E.lam t * (γ ^ (T - (t + 1)) / (2 * E.lam (t + 1)) *
        (1 - xOf E (t + 1)) * (1 - cOf E (t + 1)))) * (2 * (1 - xOf E t)) * E.lam (t + 1)
        = γ ^ (T - (t + 1)) * (E.lam t * (1 - xOf E t) * (1 - γ ^ (T - t)) * (1 - xOf E (t + 1))
          * (1 - cOf E (t + 1))) := by field_simp
    rw [e3] at e2
    rw [e2, hpow]; ring
  have hτt := E.τ_pos t htT.le
  have hτ' := E.τ_pos (t + 1) htT
  have hu := E.hτu
  have l1 := E.lam_sq_eq ht1 htT.le
  have l2 := E.lam_sq_eq (t := t + 1) (by omega) htT
  have s2 := E.one_sub_x (t := t + 1) (by omega) htT
  rw [Nat.add_sub_cancel] at s2
  -- `λ_t² (1 - x') = λ-free`: `λ_t² = τ_u x/τ_t`, `λ'² = τ_u x' (1-x')/τ_t`
  have l3 : (E.lam (t + 1)) ^ 2 = τu / E.τ t * (xOf E (t + 1) * (1 - xOf E (t + 1))) := by
    rw [l2, s2]; field_simp
  have l4 : (E.lam t) ^ 2 = τu / E.τ t * xOf E t := by rw [l1]; ring
  have h2 := congrArg (fun u => u ^ 2) h1
  simp only [mul_pow] at h2
  rw [l3, l4] at h2
  have hk : 0 < τu / E.τ t * (1 - xOf E (t + 1)) := by positivity
  apply mul_left_cancel₀ hk.ne'
  linear_combination h2

end LinearEquilibrium

end MVT2
