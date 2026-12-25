import Teesi.Fama

/-!
# Fama's considered view: the strongest reconstruction (premises P1-P7)

`Teesi/Fama.lean` formalizes the *verbal* argument of 1965/1970 (number, competition,
independence). This file formalizes the *strongest* reconstruction of Fama's position, assembled
from his technical texts (1965 *Journal of Business*, 1970, 1991, and Fama and French, *Journal of
Financial Economics* 2007). It is the version a defender of Fama would choose, and it is built so
that it cannot be called a straw man: the informed, the arbitrageurs and the capital they hold are
all in the model.

## The premises (numbering of the reconstruction, not of `Teesi/Fama.lean`)

* **P1 (definition).** The market is `δ`-efficient when `‖p - V‖ ≤ δ`. Full efficiency (`δ = 0`) is
  "an extreme null hypothesis" (Fama 1970, p. 388); the economically sensible version allows `δ` up
  to information and trading costs (Fama 1991, p. 1575).
* **P2 (aggregation).** The price is the capital-weighted mean of the members' valuations,
  `p = Σ wᵢ Xᵢ`, with `wᵢ` the shares of invested capital (the weighted averages of investor
  assessments of Lintner 1969, reviewed in Fama and French 2007, JFE 83, Section 1; Proposition 1
  of the paper).
* **P3 (competition and arbitrage).** Informed traders, who value at `V`, are members of the
  population and trade against deviations. Their effect depends "more on the extent of their
  resources than on their number" (Fama 1965, *Journal of Business*, p. 40).
* **P4 (number).** "If there are enough superior analysts, their existence will be sufficient to
  insure that actual market prices are, on the basis of all available information, best estimates of
  intrinsic values" (Fama 1965, *Journal of Business*, p. 40); "'sufficient numbers' of investors"
  (Fama 1970, p. 388).
* **P5 (coverage, Fama's own form).** The capital-weighted average of valuations is correct
  (within `δ`): `‖Σ wᵢ (Xᵢ - V)‖ ≤ δ`. Fama and French state the condition themselves: if the
  relevant weighted averages of assessments are correct, prices are set as if there were complete
  agreement, and the way they must be correct "is, however, quite specific, and thus unlikely,
  except perhaps as an approximation" (Fama and French 2007, JFE 83, Section 1); in their own model
  "a necessary condition for CAPM pricing when there is disagreement is that misinformed investors
  in aggregate hold the market portfolio" (Section 2.1).
* **P6 (the wealth branch).** Informed capital share `x` at `V`, misinformed aggregate `D`:
  `p = x V + (1 - x) D`, hence `‖p - V‖ = (1 - x) ‖D - V‖` (`fama_p6_varallisuusosuus`). In Fama
  and French (2007, JFE 83, Section 2.1, Eq. (1)) `x` is the informed investors' proportion of the
  market value of risky assets, and the distortions depend on their "share of invested wealth"
  (Section 4.1).
* **P7 (identity).** The sufficient condition of 1970: "all agree on the implications of current
  information for the current price" (Fama 1970, p. 387); with a common valuation `X₁` the market is
  efficient iff `‖X₁ - V‖ ≤ δ` (`fama_p7_identiteetti`).

## What is proved

* **`fama_harkittu`.** On the considered view the conclusion follows: P5 gives `δ`-efficiency, and
  P5 is also necessary for it. The proof is one line, which is the point: once the price is the
  capital-weighted mean, the conclusion *is* P5. Everything that is substantial in the argument is
  in whether P5 is true of the existing population.
* **`fama_lukumaara`.** The number premise does not give P5: for every `N` there is a population
  with at least `N` informed analysts valuing exactly at `V` (so the value is in the convex hull: the
  hull form of coverage holds, and P3 holds with positive capital), at least `N` misinformed
  investors, equal weights, and a price at distance `‖X - V‖ / 2` from value.
  `fama_harkittu_entymeema` packages (a) and (b): with P3 and P4 as premises the argument is an
  enthymeme whose missing premise is P5.
* **Capital-weighted form (`paaoma_*`, `tulokas_*`).** Weights are capital shares, not free
  parameters. New investors holding the capital share `s` move the price by exactly `s` times the
  distance between their aggregate and the old price (`tulokas_siirto`), whatever their number; if
  they value correctly, the gap becomes exactly `(1 - s)` times the old gap (`tulokas_oikein`). A
  billion correct entrants with a small capital share leave almost the whole gap
  (`tulokkaat_miljardi`). The market is `δ`-efficient iff the informed share is at least
  `1 - δ / ‖D - V‖` (`paaomaosuus_kynnys`). This is the thesis in its capital-weighted form: the
  existing population is a restricted set *weighted by capital*.
* **Evidence (`evidenssi_ei_sertifioi`).** A constant common error leaves every return series
  unchanged, so no function of price changes separates efficient from inefficient prices. Caution
  (panel 3): a permanent constant error is a bubble case. It has no terminal condition, which
  Proposition 4 (`Fama.prop4_terminal`) uses to rule it out, and the price changes here carry no
  dividends. It is not a case of Theorem 5, which concerns errors that revert, and it is not
  intended for the paper. Theorem 5 itself is not formalized; only its final arithmetic lemma
  (`Teesi.theorem5_valinta`) is.
-/

open Finset

namespace Teesi

/-! ## P1, P2: efficiency and the capital-weighted price -/

section Yleinen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **P1.** `δ`-efficiency of a price `p` for the value `V`. -/
def Tehokas (δ : ℝ) (p V : E) : Prop := ‖p - V‖ ≤ δ

/-- **Aggregation identity (P2).** The price error is the capital-weighted sum of the members'
errors: `p - V = Σ wᵢ (Xᵢ - V)`. Informed members (`Xᵢ = V`) contribute nothing. -/
theorem hinta_sub_arvo {ι : Type*} [Fintype ι] (P : Populaatio ι E) (V : E) :
    hinta P - V = ∑ i, P.paino i • (P.arvio i - V) := by
  simp only [smul_sub, Finset.sum_sub_distrib, hinta, ← Finset.sum_smul, P.paino_summa, one_smul]

/-- The strongest reconstruction as a class of models: a finite population (P2: the price is its
capital-weighted mean), a value `V` and a tolerance `δ` (P1). -/
structure HarkittuMalli (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ι : Type
  [fin : Fintype ι]
  P : Populaatio ι E
  V : E
  δ : ℝ

attribute [instance] HarkittuMalli.fin

namespace HarkittuMalli

/-- **C_F (conclusion).** The market price is `δ`-efficient. -/
def C (m : HarkittuMalli E) : Prop := Tehokas m.δ (hinta m.P) m.V

/-- **P3 (arbitrage capital is present).** Some member values exactly at `V` and holds a positive
share of capital. Then `V` lies in the convex hull of the valuations: hull coverage holds. -/
def P3 (m : HarkittuMalli E) : Prop := ∃ i, m.P.arvio i = m.V ∧ 0 < m.P.paino i

/-- **P4 (number), in its strongest form.** At least `N` members, *all with equal capital*
(no concentration), and at least `N` of them informed ("enough superior analysts"). -/
def P4 (N : ℕ) (m : HarkittuMalli E) : Prop :=
  N ≤ Fintype.card m.ι ∧ (∀ i j, m.P.paino i = m.P.paino j) ∧
    ∃ A : Finset m.ι, N ≤ A.card ∧ ∀ i ∈ A, m.P.arvio i = m.V

/-- **P5 (coverage in Fama's own form).** The capital-weighted average of valuations is within `δ`
of value: the capital-weighted errors sum to (nearly) zero. -/
def P5 (m : HarkittuMalli E) : Prop := ‖∑ i, m.P.paino i • (m.P.arvio i - m.V)‖ ≤ m.δ

/-- Hull coverage (the weak form, R1's "veil"): `V` is in the closed convex hull of the valuations. -/
def Verho (m : HarkittuMalli E) : Prop := m.V ∈ closure (convexHull ℝ (Set.range m.P.arvio))

/-- P3 implies hull coverage: one informed member suffices for the weak form. -/
theorem verho_of_P3 (m : HarkittuMalli E) (h : m.P3) : m.Verho := by
  obtain ⟨i, hi, -⟩ := h
  exact subset_closure (subset_convexHull ℝ _ ⟨i, hi⟩)

end HarkittuMalli

/-- **`fama_harkittu`: on Fama's considered view the conclusion follows, and P5 is necessary.**
For every model, P5 (the capital-weighted errors sum to within `δ` of zero) holds iff the
price is `δ`-efficient. Hence the argument `P1, P2, P5 ⊢ C_F` is valid and `P1, P2, C_F ⊢ P5`. -/
theorem fama_harkittu :
    Pateva (fun m : HarkittuMalli E => m.P5) HarkittuMalli.C ∧
      Pateva (fun m : HarkittuMalli E => m.C) HarkittuMalli.P5 := by
  have h : ∀ m : HarkittuMalli E, m.C ↔ m.P5 := fun m => by
    unfold HarkittuMalli.C HarkittuMalli.P5 Tehokas
    rw [hinta_sub_arvo]
  exact ⟨fun m hm => (h m).mpr hm, fun m hm => (h m).mp hm⟩

/-- Necessity of hull coverage at the level `δ`: a `δ`-efficient price forces the value to be within
`δ` of the convex hull of the valuations. (Necessary, not sufficient: see `fama_lukumaara`.) -/
theorem fama_harkittu_verho (m : HarkittuMalli E) (h : m.C) :
    Metric.infDist m.V (convexHull ℝ (Set.range m.P.arvio)) ≤ m.δ :=
  (infDist_le_virhe m.P (fun i => Set.mem_range_self i) m.V).trans h

/-! ## The number premise without P5 -/

/-- The population of `k` informed members at `V` and `n` misinformed members at `X`, all with the
same capital `1/(k+n)`. -/
noncomputable def kaksiRyhmaa (k n : ℕ) [NeZero (k + n)] (V X : E) :
    Populaatio (Fin k ⊕ Fin n) E where
  arvio := Sum.elim (fun _ => V) (fun _ => X)
  paino := fun _ => 1 / ((k + n : ℕ) : ℝ)
  paino_nonneg := fun _ => by positivity
  paino_summa := by
    have : ((k + n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp

/-- The price error of the two-group population: `p - V = n/(k+n) • (X - V)`. -/
theorem kaksiRyhmaa_virhe (k n : ℕ) [NeZero (k + n)] (V X : E) :
    hinta (kaksiRyhmaa k n V X) - V = ((n : ℝ) / ((k + n : ℕ) : ℝ)) • (X - V) := by
  rw [hinta_sub_arvo]
  simp only [kaksiRyhmaa, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_self, smul_zero,
    Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← smul_assoc, nsmul_eq_mul]
  congr 1
  ring

/-- **`fama_lukumaara`: number without P5 does not give the conclusion, for every `N`.**
Let `X ≠ V` be a common error and `0 ≤ δ < ‖X - V‖ / 2`. For every `N` there is a model with
* at least `N` members, all with equal capital (P4, no concentration),
* at least `N` informed members valuing exactly at `V` with positive capital (P3, "enough superior
  analysts"), so that the value is in the convex hull of the valuations (hull coverage holds),

whose price is *not* `δ`-efficient (C_F fails), and therefore P5 fails. -/
theorem fama_lukumaara {V X : E} {δ : ℝ} (hδ : δ < ‖X - V‖ / 2) (N : ℕ) :
    ∃ m : HarkittuMalli E, m.V = V ∧ m.δ = δ ∧ m.P4 N ∧ m.P3 ∧ m.Verho ∧ ¬ m.C ∧ ¬ m.P5 := by
  have : NeZero ((N + 1) + (N + 1)) := ⟨by omega⟩
  let m : HarkittuMalli E := ⟨Fin (N + 1) ⊕ Fin (N + 1), kaksiRyhmaa (N + 1) (N + 1) V X, V, δ⟩
  have hP3 : m.P3 := ⟨Sum.inl 0, rfl, by
    show (0 : ℝ) < 1 / (((N + 1) + (N + 1) : ℕ) : ℝ); positivity⟩
  have hnotC : ¬ m.C := by
    intro h
    unfold HarkittuMalli.C Tehokas at h
    change ‖hinta (kaksiRyhmaa (N + 1) (N + 1) V X) - V‖ ≤ δ at h
    rw [kaksiRyhmaa_virhe, norm_smul] at h
    have hr : ‖((N + 1 : ℕ) : ℝ) / (((N + 1) + (N + 1) : ℕ) : ℝ)‖ = 1 / 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      push_cast
      field_simp
      ring
    rw [hr] at h
    linarith
  refine ⟨m, rfl, rfl, ⟨?_, fun _ _ => rfl, ?_⟩, hP3, HarkittuMalli.verho_of_P3 m hP3, hnotC,
    fun h => hnotC (fama_harkittu.1 m h)⟩
  · show N ≤ Fintype.card (Fin (N + 1) ⊕ Fin (N + 1))
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · -- the informed members `inl j` all value at `V`
    refine ⟨Finset.univ.map Function.Embedding.inl, ?_, ?_⟩
    · simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
    · intro i hi
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hi
      obtain ⟨j, rfl⟩ := hi
      rfl

/-- **The considered view with number as a premise is an enthymeme whose missing premise is P5.**
For every `N`, over models with at least `N` equally capitalized members, at least `N` of them
informed with positive capital (P3, P4): the conclusion does not follow; it follows when P5 is
added; and P5 is necessary for it. Holds in every nontrivial real normed space `E` (one
security: `E = ℝ`; several securities: `E = ℝⁿ`). -/
theorem fama_harkittu_entymeema [Nontrivial E] (N : ℕ) :
    Entymeema (fun m : HarkittuMalli E => m.P4 N ∧ m.P3) HarkittuMalli.C HarkittuMalli.P5 where
  ei_pateva := fun h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hδ : (0 : ℝ) < ‖v - 0‖ / 2 := by rw [sub_zero]; exact half_pos (norm_pos_iff.mpr hv)
    obtain ⟨m, -, -, h4, h3, -, hC, -⟩ := fama_lukumaara (V := (0 : E)) (X := v) hδ N
    exact hC (h m ⟨h4, h3⟩)
  pateva_premissilla := fun m h => fama_harkittu.1 m h.2
  premissi_valttamaton := fun m h => fama_harkittu.2 m h.2

/-! ## P6, P7 and the capital-weighted form -/

/-- Entry of new capital: the population `P` keeps the share `1 - s` of capital, the entrants `Q`
(any number, any valuations) hold the share `s`. -/
noncomputable def yhdista {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Populaatio ι E)
    (Q : Populaatio κ E) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Populaatio (ι ⊕ κ) E where
  arvio := Sum.elim P.arvio Q.arvio
  paino := Sum.elim (fun i => (1 - s) * P.paino i) (fun j => s * Q.paino j)
  paino_nonneg := by
    rintro (i | j)
    · exact mul_nonneg (by linarith) (P.paino_nonneg i)
    · exact mul_nonneg hs0 (Q.paino_nonneg j)
  paino_summa := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, P.paino_summa,
      Q.paino_summa]
    ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The price after entry is the capital-weighted mean of the two group prices. -/
theorem hinta_yhdista (P : Populaatio ι E) (Q : Populaatio κ E) (s : ℝ) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : hinta (yhdista P Q s hs0 hs1) = (1 - s) • hinta P + s • hinta Q := by
  simp only [hinta, yhdista, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_smul,
    Finset.smul_sum]

/-- **Entry moves the price by exactly `s` times the distance**: new capital with share `s` moves
the price by `s ‖q - p‖`, where `q` is the entrants' capital-weighted valuation and `p` the old
price, whatever the number of entrants. -/
theorem tulokas_siirto (P : Populaatio ι E) (Q : Populaatio κ E) (s : ℝ) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    ‖hinta (yhdista P Q s hs0 hs1) - hinta P‖ = s * ‖hinta Q - hinta P‖ := by
  rw [hinta_yhdista]
  have : (1 - s) • hinta P + s • hinta Q - hinta P = s • (hinta Q - hinta P) := by
    simp only [sub_smul, one_smul, smul_sub]; abel
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]

/-- **Bounds on the gap after entry.** With entrants' aggregate `q` and old gap `‖p - V‖`:
`(1-s)‖p - V‖ - s‖q - V‖ ≤ ‖p' - V‖ ≤ (1-s)‖p - V‖ + s‖q - V‖`. -/
theorem tulokas_kuilu (P : Populaatio ι E) (Q : Populaatio κ E) (s : ℝ) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (V : E) :
    (1 - s) * ‖hinta P - V‖ - s * ‖hinta Q - V‖ ≤ ‖hinta (yhdista P Q s hs0 hs1) - V‖ ∧
      ‖hinta (yhdista P Q s hs0 hs1) - V‖ ≤ (1 - s) * ‖hinta P - V‖ + s * ‖hinta Q - V‖ := by
  have hs1' : 0 ≤ 1 - s := by linarith
  have key : hinta (yhdista P Q s hs0 hs1) - V = (1 - s) • (hinta P - V) + s • (hinta Q - V) := by
    rw [hinta_yhdista]; simp only [smul_sub, sub_smul, one_smul]; abel
  have nP : ‖(1 - s) • (hinta P - V)‖ = (1 - s) * ‖hinta P - V‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs1']
  have nQ : ‖s • (hinta Q - V)‖ = s * ‖hinta Q - V‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  rw [key]
  constructor
  · have h2 := norm_sub_le ((1 - s) • (hinta P - V) + s • (hinta Q - V)) (s • (hinta Q - V))
    rw [add_sub_cancel_right, nP, nQ] at h2
    linarith
  · calc _ ≤ ‖(1 - s) • (hinta P - V)‖ + ‖s • (hinta Q - V)‖ := norm_add_le _ _
      _ = _ := by rw [nP, nQ]

/-- **Correct entrants close exactly the fraction `s` of the gap.** If the entrants' aggregate is
the value, the gap after entry is exactly `(1 - s)` times the old gap, however many they are. -/
theorem tulokas_oikein (P : Populaatio ι E) (Q : Populaatio κ E) (s : ℝ) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (V : E) (hQ : hinta Q = V) :
    ‖hinta (yhdista P Q s hs0 hs1) - V‖ = (1 - s) * ‖hinta P - V‖ := by
  have h := tulokas_kuilu P Q s hs0 hs1 V
  rw [hQ, sub_self, norm_zero, mul_zero, sub_zero, add_zero] at h
  exact le_antisymm h.2 h.1

/-- **A billion correct entrants with capital share `s`**: there is an entrant population with at
least `10⁹` members, every one valuing exactly at `V`, after whose entry the gap is exactly
`(1 - s)` times the old gap. Number of entrants does not appear; their capital share does. -/
theorem tulokkaat_miljardi (P : Populaatio ι E) (V : E) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ n ≥ 10 ^ 9, ∃ Q : Populaatio (Fin n) E, (∀ j, Q.arvio j = V) ∧
      ‖hinta (yhdista P Q s hs0 hs1) - V‖ = (1 - s) * ‖hinta P - V‖ :=
  ⟨10 ^ 9 + 1, Nat.le_succ _, tasaPopulaatio _ V, fun _ => rfl,
    tulokas_oikein P _ s hs0 hs1 V (hinta_identiteetti _ V (fun _ => rfl))⟩

/-- **Entrants cannot move the price further than their capital share allows.** If the old gap is
`g = ‖p - V‖` and the entrants hold share `s`, then the new gap is at least `(1 - s) g - s r`, where
`r` is the distance of the entrants' aggregate from value; with correct entrants (`r = 0`) the new
gap is at least `(1 - s) g`. Hence `δ`-efficiency after entry requires `(1 - s) g - s r ≤ δ`. -/
theorem tulokas_ei_riita (P : Populaatio ι E) (Q : Populaatio κ E) (s : ℝ) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (V : E) {δ : ℝ} (h : Tehokas δ (hinta (yhdista P Q s hs0 hs1)) V) :
    (1 - s) * ‖hinta P - V‖ - s * ‖hinta Q - V‖ ≤ δ :=
  (tulokas_kuilu P Q s hs0 hs1 V).1.trans h

/-- **P6 (Fama and French 2007, JFE 83, Sections 2.1 and 4.1, wealth branch).** Informed investors (aggregate valuation `V`) hold
the capital share `x`, the misinformed (population `Q`, aggregate `D = hinta Q`) the share `1 - x`.
Then `p = x V + (1 - x) D` and `‖p - V‖ = (1 - x) ‖D - V‖`: the error depends on the informed share
and on the misinformed aggregate, not on how many investors there are. -/
theorem fama_p6_varallisuusosuus (I : Populaatio ι E) (Q : Populaatio κ E) (V : E)
    (hI : hinta I = V) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    hinta (yhdista I Q (1 - x) (by linarith) (by linarith)) = x • V + (1 - x) • hinta Q ∧
      ‖hinta (yhdista I Q (1 - x) (by linarith) (by linarith)) - V‖ = (1 - x) * ‖hinta Q - V‖ := by
  have hp : hinta (yhdista I Q (1 - x) (by linarith) (by linarith)) = x • V + (1 - x) • hinta Q := by
    rw [hinta_yhdista, hI, sub_sub_cancel]
  refine ⟨hp, ?_⟩
  rw [hp]
  have : x • V + (1 - x) • hinta Q - V = (1 - x) • (hinta Q - V) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

/-- **Capital requirement.** In the setting of P6 with a misinformed aggregate `D ≠ V` and
`δ ≥ 0`, the market is `δ`-efficient iff the informed capital share is at least
`1 - δ / ‖D - V‖`. -/
theorem paaomaosuus_kynnys (I : Populaatio ι E) (Q : Populaatio κ E) (V : E) (hI : hinta I = V)
    (hD : hinta Q ≠ V) {δ : ℝ} (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tehokas δ (hinta (yhdista I Q (1 - x) (by linarith) (by linarith))) V ↔
      1 - δ / ‖hinta Q - V‖ ≤ x := by
  have hpos : 0 < ‖hinta Q - V‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hD)
  unfold Tehokas
  rw [(fama_p6_varallisuusosuus I Q V hI x hx0 hx1).2]
  have e : 1 - δ / ‖hinta Q - V‖ ≤ x ↔ (1 - x) * ‖hinta Q - V‖ ≤ δ := by
    rw [sub_le_comm, le_div_iff₀ hpos]
  exact e.symm

/-- **P7 (the sufficient condition of 1970).** If all agree (`Xᵢ = X₁` for every member), the
market is `δ`-efficient iff `‖X₁ - V‖ ≤ δ`, for every number of investors and every weighting. -/
theorem fama_p7_identiteetti (P : Populaatio ι E) (X₁ V : E) (h : ∀ i, P.arvio i = X₁) (δ : ℝ) :
    Tehokas δ (hinta P) V ↔ ‖X₁ - V‖ ≤ δ := by
  unfold Tehokas
  rw [virhe_identiteetti P X₁ V h]

/-- **P3 (arbitrage acts inside the hull).** Arbitrageurs are members of the population: if every
member's valuation, the arbitrageurs' included, lies in `S`, the price lies in the convex hull of
`S` (the coverage bound applies to the population *with* its arbitrageurs). -/
theorem fama_p3_arbitraasi_verhossa (P : Populaatio ι E) {S : Set E} (h : ∀ i, P.arvio i ∈ S) :
    hinta P ∈ convexHull ℝ S :=
  hinta_mem_convexHull P h

end Yleinen

/-! ## Evidence: a constant common error is invisible to returns -/

section Evidenssi

variable {E : Type*} [AddCommGroup E]

/-- Returns (price changes) of a price path. -/
def tuotot (p : ℕ → E) : ℕ → E := fun t => p (t + 1) - p t

/-- A constant error `d` in the price `p_t = V_t + d` leaves every return unchanged. -/
theorem tuotot_vakiovirhe (V : ℕ → E) (d : E) : tuotot (fun t => V t + d) = tuotot V := by
  funext t
  simp only [tuotot]
  abel

/-- **A permanent constant error is invisible to price changes (bubble case, no terminal
condition).** There is no test
on return series that accepts exactly the efficient price paths: for any test `T`, any value path
`V` and any common error `d ≠ 0`, `T` gives the same verdict on the efficient path `V` and on the
inefficient path `V + d`. Without a terminal condition this is the rational-bubble case, which
Proposition 4 excludes when `p_T = X`; it is not Theorem 5, which concerns reverting errors and is
not formalized (only its arithmetic lemma `Teesi.theorem5_valinta` is). -/
theorem evidenssi_ei_sertifioi (T : (ℕ → E) → Prop) (V : ℕ → E) (d : E) :
    T (tuotot (fun t => V t + d)) ↔ T (tuotot V) := by
  rw [tuotot_vakiovirhe]

/-- Consequently no return test separates efficient from inefficient prices whenever a nonzero
error is possible. -/
theorem ei_erottavaa_testia [Nontrivial E] :
    ¬ ∃ T : (ℕ → E) → Prop, ∀ (V : ℕ → E) (d : E), T (tuotot (fun t => V t + d)) ↔ d = 0 := by
  rintro ⟨T, hT⟩
  obtain ⟨d, hd⟩ := exists_ne (0 : E)
  have h1 := hT 0 d
  have h0 := hT 0 0
  rw [evidenssi_ei_sertifioi T] at h1 h0
  exact hd (h1.mp (h0.mpr rfl))

end Evidenssi

end Teesi
