# Lean checks for the appendices on the crowd and on published data

These files check, in the proof assistant Lean 4 with Mathlib, some of the statements in Appendix A
("The crowd: when mistakes cancel and when they do not") and Appendix D ("How alike are
mistakes?"). Not everything in those appendices is checked.

## What is checked

The statements are in `Crowd/Statements.lean`, one theorem or a few for each result, worded as in
the text.

| Result in the text | Theorems in `Crowd` | Limits |
|---|---|---|
| Proposition A.2, a closed population | `closed_population`, `closed_population_linear` | |
| Theorem A.3, coverage, all six parts | `coverage_i` to `coverage_vi`, `coverage_ii_uniform` | Assumption A.1 is a hypothesis, state by state |
| Lemma A.4, the floor of likeness | `floor_of_likeness` | |
| Theorem A.6, composition, not number | `composition`, `composition_floor_mono` | within Assumption A.5 |
| After Proposition A.7, directions in s and K | `directions` | fixed law of D/s with a finite mean; the normal formula is not checked |
| Theorem A.8, tests on returns | `choice_of_theta`, `choice_of_theta_exists` | only the last arithmetic step, the choice of ϑ; not the bound on relative entropy, not Pinsker, not the power statement |
| Lemma D.1, groups and persons | `groups_and_persons` | the two formulas for equal weights; not random trade sizes, not the bound on the effective group size |

A checked theorem says that the conclusion follows from the hypotheses. It does not say that the
hypotheses describe a real market.

## How to run it

You need [elan](https://github.com/leanprover/elan). The Lean version is fixed in `lean-toolchain`
(4.36.0) and the Mathlib commit in `lake-manifest.json`. Then, in this folder:

    sh check.sh

If Mathlib is not yet there, the script downloads its compiled files first (several gigabytes). It
builds the project, prints the axioms behind every theorem listed in `AxiomCheck.lean`, and fails if
the sources contain `sorry`, `admit`, `native_decide` or a declared axiom, or if a theorem rests on
anything other than `propext`, `Classical.choice` and `Quot.sound`. The output of our last run is in
`check.out`.

## Layout

- `Crowd/Statements.lean`: the statements of the text.
- `Teesi/`, `Fama/`: the files the proofs rest on, copied unchanged from a larger development
  written for an earlier paper. Their comments are partly in Finnish, and the theorem numbers in
  those comments are the earlier paper's, not the appendix numbers above.

## Finnish names in `Teesi/`

| Name or word | English |
|---|---|
| `Teesi` | thesis (the folder and namespace) |
| `Populaatio` | population of investors |
| `arvio` | valuation |
| `paino` | weight |
| `hinta` | price |
| `arvo` | value |
| `virhe` | error, mistake |
| `verho` | (convex) hull |
| `kattavuus`, `kattavuuslause`, `kattavuus_riittaa` | coverage, coverage theorem, coverage suffices |
| `lukumaara_ei_riita` | number is not enough |
| `ei_lukumaaratehokkuutta` | no efficiency by number |
| `miljardi_sijoittajaa` | a billion investors |
| `identiteetti` | the case where all hold the same valuation; also an algebraic identity |
| `tasaPopulaatio`, `tasahinta` | equal-weight population, equal-weight price |
| `nollajoukko` | population where everyone values at zero |
| `yksipuolinen` | one-sided |
| `puoliavaruus` | half-space |
| `prop1_valissa` | the price lies in between |
| `valikoituminen` | selection |
| `tasapaino`, `lattia`, `kynnys`, `toleranssi` | equilibrium, floor, threshold, tolerance |
| `olemassa`, `yksikasitteinen`, `monotoninen` | exists, unique, monotone |
| `voitto` | profit |
| `tehollinen_lukumaara` | effective number |
| `keskiarvo`, `korrelaatio` | mean, correlation |
| `valinta` | choice |
| `korollaari` | corollary |
| `kumoutuminen` | cancelling out of errors |
| `riippumattomuus`, `riippumaton` | independence, independent |
| `samoin` | identically (distributed) |
| `integroituva` | integrable |
| `Malli`, `vakioMalli` | model, constant model |
| `Markkina` | market |
| `HarkittuMalli` | the considered view (model) |
| `Pateva`, `Entymeema`, `premissi` | valid (argument), enthymeme, premise |
| `ei_seuraa`, `vastamalli` | does not follow, countermodel |
| `Laskulukema`, `Mahdollisuus` | count reading, possibility reading |
| `Tehokas` | efficient |
| `kaksiRyhmaa` | two groups |
| `tulokas`, `yhdista` | entrant, merge |
| `paaomaosuus`, `varallisuusosuus` | capital share, wealth share |
| `tuotot`, `evidenssi`, `testi` | returns, evidence, test |
| `ei_sertifioi`, `ei_erottavaa` | does not certify, no separating |
