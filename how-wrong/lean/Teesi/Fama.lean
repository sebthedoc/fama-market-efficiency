import Teesi.Hinta
import Teesi.SuuretLuvut

/-!
# Fama's argument for market efficiency as a formal argument

This file states the population argument of Fama (1965, 1970) as premises and a conclusion and
proves, in Lean 4 with Mathlib, three facts about it:

* **(a)** The conclusion does not follow from the premises of number (P1) and competition on
  information (P2): there is a countermodel (`fama_a_vastamalli`), and in fact the count
  reading of the conclusion holds for a population of valuations `S` **if and only if** nobody in
  `S` errs at all (`fama_a_laskulukema_iff`).
* **(b)** It still does not follow when independence (P3) is added: independent, identically
  distributed valuations drawn from a set that does not cover the value give a price that converges
  to the value with probability zero (`fama_b_riippumattomuus_ei_riita`, with an explicit
  countermodel `fama_b_vastamalli`).
* **(c)** It follows when the coverage premise is added, and only then: under P1-P3 the price of
  `n` equally weighted investors converges to the value almost surely **if and only if** the
  population is centred on the value (`fama_c_iff`); coverage of the value by the closed convex hull
  of the valuations is necessary (`fama_c_kattavuus_valttamaton`) but not sufficient
  (`fama_c_kattavuus_ei_riita`). Deterministically, what some finite population from `S` can price
  is exactly the closed convex hull of `S` (`fama_c_mahdollisuus_iff`).

`fama_entymeema` packages (b) and (c): the argument is an **enthymeme** (`Entymeema`), invalid
as stated, valid with the added premise, and the added premise is necessary for the conclusion.

## Fama's wording (the premises and the conclusion)

Quotations are from the printed pages. "Fama 1965a" is "The Behavior of Stock-Market Prices",
*Journal of Business* 38(1), 34-105; "Fama 1965b" is *Random Walks in Stock-Market Prices*, Selected
Papers No. 16, Graduate School of Business, University of Chicago (the text reprinted in the
*Financial Analysts Journal* 21(5); page numbers below are those of Selected Papers No. 16).

* P1 (number). "An "efficient" market is defined as a market where there are large numbers of
  rational profit-maximizers actively competing, with each trying to predict future market values of
  individual securities" (Fama 1965b, pp. 3-4). "If there are enough superior analysts, their
  existence will be sufficient to insure that actual market prices are, on the basis of all
  available information, best estimates of intrinsic values" (Fama 1965a, p. 40). The market "may be
  efficient if "sufficient numbers" of investors have ready access to available information"
  (Fama 1970, p. 388).
* P2 (competition on information). "competition among the many intelligent participants leads to a
  situation where, at any point in time, actual prices of individual securities already reflect the
  effects of information" (Fama 1965b, p. 4).
* P3 (independence). Fama grants that "There is no strong reason to expect that each individual's
  estimates of intrinsic values will be independent of the estimates made by others" and calls the
  assumptions of the Bachelier-Osborne model "rather extreme" (Fama 1965a, p. 37).
* C (conclusion). "the actions of the many competing participants should cause the actual price of a
  security to wander randomly about its intrinsic value" (Fama 1965b, p. 4).

The missing premise (coverage, centring): the population of valuations surrounds the value, so that
errors on one side are met by errors on the other. It is not stated in the passages above. Fama's
own texts circle it:

* 1965a leaves it open and answers with resources: "How many superior analysts are necessary to
  insure independence?" and "the effectiveness of the superior analysts probably depends more on the
  extent of their resources than on their number" (p. 40).
* 1970 gives a sufficient condition that contains it in its limiting form, an identity population
  whose common valuation is correct: "(iii) all agree on the implications of current information for
  the current price and distributions of future prices of each security" (p. 387); the relaxation
  to "sufficient numbers" (p. 388) keeps access and drops agreement on the correct implication.
* 1991 asks it as devil's advocate: "Or is it irrational but random over and underreaction to
  information that washes out in average returns?" (p. 1602).
* 1998 moves cancellation from investors to anomalies, "If anomalies split randomly between
  underreaction and overreaction, they are consistent with market efficiency" (p. 284), and grants
  that biases are shared: "The same biases that plague college students (the subjects of most
  cognitive psychology experiments) also occur among experts" (p. 296).
* The Nobel lecture (*Les Prix Nobel 2013*, published 2014) allows shared tastes to move prices
  persistently, "as long as they don't lead to arbitrage opportunities" (p. 383).
* Fama and French (2007, JFE 83, 667-689) state the premise explicitly. Reviewing the models in
  which prices depend on weighted averages of investor assessments, they write that the way these
  averages "must be correct is, however, quite specific, and thus unlikely, except perhaps as an
  approximation" (Fama and French 2007, JFE 83, Section 1). In their own model "a necessary
  condition for CAPM pricing when there is disagreement is that misinformed investors in aggregate
  hold the market portfolio" (Section 2.1), and the price effects of the misinformed depend on the
  informed investors' "share of invested wealth" (Section 4.1), not on any number of investors. This considered view is
  formalized in `Teesi/Harkittu.lean` (`fama_harkittu`, `fama_lukumaara`).

## How the premises are modelled

* A *valuation* of investor `i` is `X i`, the *value* is `v`, the *price* is the weighted mean of
  valuations (`Teesi.hinta`). The weighted mean is what competitive clearing among the members
  gives (Proposition 1, `Teesi.prop1_lineaarinen`); this is P2. Information enters through the
  valuations: every valuation is the member's own use of the public information, so P2 holds for
  every population in the model, including one in which everyone uses it in the same way.
* P1 is "for every `N` there is a population of at least `N` investors with equal weights `1/n`"
  (deterministic) or the limit `n → ∞` (probabilistic).
* P3 is pairwise independence with identical distribution (`IndepFun`, `IdentDistrib`), the
  strongest textbook form of the claim that errors are independent.
-/

open MeasureTheory ProbabilityTheory Filter Finset

namespace Teesi

/-! ## Arguments, validity and enthymemes -/

/-- An argument over a class of models `M` with premises `Γ` and conclusion `C` is *valid* if every
model of the premises is a model of the conclusion. -/
def Pateva {M : Type*} (Γ C : M → Prop) : Prop := ∀ m, Γ m → C m

/-- An **enthymeme** with missing premise `Q`: the argument `Γ ⊢ C` is invalid, the argument
`Γ, Q ⊢ C` is valid, and `Q` is necessary for the conclusion given `Γ` (`Γ, C ⊢ Q`). -/
structure Entymeema {M : Type*} (Γ C Q : M → Prop) : Prop where
  ei_pateva : ¬ Pateva Γ C
  pateva_premissilla : Pateva (fun m => Γ m ∧ Q m) C
  premissi_valttamaton : Pateva (fun m => Γ m ∧ C m) Q

/-! ## (a) Number and competition do not give the conclusion -/

section Deterministinen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A deterministic market: the value `arvo` and the set `S` of valuations that the existing
population can hold. -/
structure Markkina (E : Type*) where
  arvo : E
  S : Set E

/-- **P1 (large numbers).** For every `N` there is a population of at least `N` investors, each
with weight exactly `1/n`, whose valuations lie in `S`. -/
def P1 (m : Markkina E) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ P : Populaatio (Fin n) E,
    (∀ i, P.paino i = 1 / (n : ℝ)) ∧ ∀ i, P.arvio i ∈ m.S

/-- **C, count reading.** "the actions of the many competing participants" (Fama 1965b, p. 4) bring
the price within any tolerance of value: for every `ε > 0` there is `N` such that every population of at least `N`
investors from `S`, with any weights, prices within `ε` of value. -/
def Laskulukema (m : Markkina E) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ P : Populaatio (Fin n) E,
    (∀ i, P.arvio i ∈ m.S) → ‖hinta P - m.arvo‖ < ε

/-- **C, possibility reading.** Some finite population from `S` prices within any tolerance. -/
def Mahdollisuus (m : Markkina E) : Prop :=
  ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (P : Populaatio κ E),
    (∀ i, P.arvio i ∈ m.S) ∧ ‖hinta P - m.arvo‖ < ε

/-- **Coverage premise (deterministic).** The value lies in the closed convex hull of `S`. -/
def Kattavuus (m : Markkina E) : Prop := m.arvo ∈ closure (convexHull ℝ m.S)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- P1 holds for every market whose population is nonempty. -/
theorem P1_of_nonempty (m : Markkina E) (h : m.S.Nonempty) : P1 m := by
  obtain ⟨x, hx⟩ := h
  exact fun N => ⟨N + 1, Nat.le_succ N, tasaPopulaatio (N + 1) x, fun _ => rfl, fun _ => hx⟩

/-- **(a), exact form.** The count reading of Fama's conclusion holds for a population `S` if and
only if every valuation in `S` equals the value. Number buys nothing: a population with any error
in it, however small and however many investors share it, fails the count reading. -/
theorem fama_a_laskulukema_iff (m : Markkina E) : Laskulukema m ↔ m.S ⊆ {m.arvo} := by
  constructor
  · intro h x hx
    by_contra hne
    have hpos : 0 < ‖x - m.arvo‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := h _ hpos
    have := hN (N + 1) (Nat.le_succ N) (tasaPopulaatio (N + 1) x) (fun _ => hx)
    rw [hinta_identiteetti _ x (fun _ => rfl)] at this
    exact lt_irrefl _ this
  · intro h ε hε
    refine ⟨0, fun n _ P hP => ?_⟩
    have : hinta P = m.arvo := hinta_identiteetti P m.arvo (fun i => h (hP i))
    rw [this, sub_self, norm_zero]
    exact hε

/-- **(a) Countermodel.** P1 and P2 do not entail C: the identity population with valuation `1`
and value `0` has as many investors as one likes, all competing, and its price is `1`. -/
theorem fama_a_vastamalli :
    ¬ Pateva (fun m : Markkina ℝ => P1 m) Laskulukema := by
  intro h
  have hm := h ⟨0, {1}⟩ (P1_of_nonempty _ ⟨1, rfl⟩)
  have := (fama_a_laskulukema_iff _).mp hm (Set.mem_singleton 1)
  norm_num at this

/-- **(a), general form.** For every nonempty population `S` with an error in it, P1 holds and the
count reading fails. -/
theorem fama_a_ei_seuraa (m : Markkina E) (hS : m.S.Nonempty) (hvirhe : ∃ x ∈ m.S, x ≠ m.arvo) :
    P1 m ∧ ¬ Laskulukema m := by
  refine ⟨P1_of_nonempty m hS, fun h => ?_⟩
  obtain ⟨x, hx, hne⟩ := hvirhe
  exact hne ((fama_a_laskulukema_iff m).mp h hx)

/-- **(c), deterministic form.** What some finite population from `S` can price is exactly the
closed convex hull of `S`: the possibility reading holds if and only if the coverage premise holds. -/
theorem fama_c_mahdollisuus_iff (m : Markkina E) : Mahdollisuus m ↔ Kattavuus m :=
  kattavuus_iff

/-- **Coverage is not enough for the count reading.** `S = {-1, 1}` covers the value `0`, yet the
count reading fails: the population may consist of investors at `1` only. -/
theorem fama_kattavuus_ei_laskulukemaa :
    Kattavuus (⟨0, {-1, 1}⟩ : Markkina ℝ) ∧ ¬ Laskulukema (⟨0, {-1, 1}⟩ : Markkina ℝ) := by
  constructor
  · apply subset_closure
    have h : (0 : ℝ) = (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) := by norm_num
    rw [h]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  · intro h
    have := (fama_a_laskulukema_iff _).mp h (show (1 : ℝ) ∈ ({-1, 1} : Set ℝ) by simp)
    norm_num at this

end Deterministinen

/-! ## (b) and (c): independence, sufficient numbers and the missing premise -/

section Stokastinen

/-- A probabilistic model of Fama's premises for one security. P1 ("sufficient numbers", Fama 1970, p. 388) is the
limit `n → ∞` of the price `tasahinta X n` of `n` equally weighted investors (P2: competitive
clearing gives the mean). P3 (independent estimates, Fama 1965a, p. 37) is pairwise independence with identical
distribution. -/
structure IIDMalli where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  X : ℕ → Ω → ℝ
  integroituva : Integrable (X 0) μ
  riippumaton : Pairwise (fun i j => IndepFun (X i) (X j) μ)
  samoin : ∀ i, IdentDistrib (X i) (X 0) μ μ
  arvo : ℝ

attribute [instance] IIDMalli.mΩ IIDMalli.prob

/-- **C (probabilistic).** The price converges to value almost surely as the number of investors
grows. -/
def IIDMalli.C (m : IIDMalli) : Prop :=
  ∀ᵐ ω ∂m.μ, Tendsto (fun n => tasahinta m.X n ω) atTop (nhds m.arvo)

/-- **Q, the missing premise (centring).** The common law of valuations is centred on value: the
population surrounds the value, so that errors on one side are met by errors on the other. -/
def IIDMalli.Q (m : IIDMalli) : Prop := ∫ ω, m.X 0 ω ∂m.μ = m.arvo

/-- **(c) Iff.** Under P1-P3 the conclusion holds exactly when the population is centred on
value. -/
theorem fama_c_iff (m : IIDMalli) : m.C ↔ m.Q :=
  kumoutuminen_iff m.X m.integroituva m.riippumaton m.samoin m.arvo

/-- **(b) Independence without coverage.** If every valuation lies in `S` almost surely and the
value is outside the closed convex hull of `S`, the price converges to value with probability zero,
however many independent investors are added. -/
theorem fama_b_riippumattomuus_ei_riita (m : IIDMalli) {S : Set ℝ}
    (hS : ∀ᵐ ω ∂m.μ, m.X 0 ω ∈ S) (hv : m.arvo ∉ closure (convexHull ℝ S)) :
    ∀ᵐ ω ∂m.μ, ¬ Tendsto (fun n => tasahinta m.X n ω) atTop (nhds m.arvo) :=
  riippumattomuus_ei_korvaa_kattavuutta m.X m.integroituva m.riippumaton m.samoin hS hv

/-- **Coverage is necessary.** If the conclusion holds, the value lies in the closed convex hull of
every set that contains the valuations almost surely. -/
theorem fama_c_kattavuus_valttamaton (m : IIDMalli) (hC : m.C) {S : Set ℝ}
    (hS : ∀ᵐ ω ∂m.μ, m.X 0 ω ∈ S) : m.arvo ∈ closure (convexHull ℝ S) := by
  by_contra hv
  have h := (fama_b_riippumattomuus_ei_riita m hS hv).and hC
  obtain ⟨ω, h1, h2⟩ := h.exists
  exact h1 h2

/-- The constant model: every investor values the security at `x`, the value is `v`. Constant
random variables are independent and identically distributed. -/
noncomputable def vakioMalli (x v : ℝ) : IIDMalli where
  Ω := Unit
  μ := Measure.dirac ()
  X := fun _ _ => x
  integroituva := integrable_const x
  riippumaton := fun _ _ _ => indepFun_const_left x (fun _ => x)
  samoin := fun _ => IdentDistrib.refl aemeasurable_const
  arvo := v

lemma vakioMalli_Q (x v : ℝ) : (vakioMalli x v).Q ↔ x = v := by
  show ∫ _ : Unit, x ∂(Measure.dirac ()) = v ↔ x = v
  rw [integral_const]
  simp

/-- **(b) Countermodel.** Independent, identically distributed valuations, any number of investors,
and the price never reaches value: valuations `1`, value `0`. -/
theorem fama_b_vastamalli : ¬ (vakioMalli 1 0).C := by
  rw [fama_c_iff, vakioMalli_Q]
  norm_num

/-- **Coverage of the set is not sufficient.** The valuations lie in `{-1, 1}`, whose hull contains
the value `0`, but if the law puts all its mass at `1` the price converges to `1`. -/
theorem fama_c_kattavuus_ei_riita :
    (∀ᵐ ω ∂(vakioMalli 1 0).μ, (vakioMalli 1 0).X 0 ω ∈ ({-1, 1} : Set ℝ)) ∧
    (0 : ℝ) ∈ closure (convexHull ℝ ({-1, 1} : Set ℝ)) ∧ ¬ (vakioMalli 1 0).C :=
  ⟨Eventually.of_forall fun _ => by simp [vakioMalli],
    fama_kattavuus_ei_laskulukemaa.1, fama_b_vastamalli⟩

/-- **Fama's argument is an enthymeme, and the missing premise is centring on value.**
Over all models of P1-P3 (sufficient numbers, competition, independence):
the conclusion does not follow; it follows when `Q` is added; and `Q` is necessary for it. -/
theorem fama_entymeema : Entymeema (fun _ : IIDMalli => True) IIDMalli.C IIDMalli.Q where
  ei_pateva := fun h => fama_b_vastamalli (h _ trivial)
  pateva_premissilla := fun m h => (fama_c_iff m).mpr h.2
  premissi_valttamaton := fun m h => (fama_c_iff m).mp h.2

/-- **The deterministic count reading is not even an enthymeme with the coverage premise:** adding
coverage does not make it valid. The premise the count reading needs is that nobody errs. -/
theorem fama_laskulukema_ei_pelastu :
    ¬ Pateva (fun m : Markkina ℝ => P1 m ∧ Kattavuus m) Laskulukema := by
  intro h
  exact fama_kattavuus_ei_laskulukemaa.2
    (h _ ⟨P1_of_nonempty _ ⟨1, by simp⟩, fama_kattavuus_ei_laskulukemaa.1⟩)

end Stokastinen

end Teesi
