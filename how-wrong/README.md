# How wrong can a price be?

Prices are said to be right because mistakes cancel, and because anyone who spots a wrong price can earn by
correcting it. Both reasons have a condition. Mistakes cancel only if they are not alike. Those who correct must
know the value, be able to act, gain by it, hold out until they are paid, and have something to compare the price
with.

This text follows the two conditions to their end: why a price can become absurd, what keeps it there, and what
brings it back. For each cause it gives the mechanism, a published case with numbers, what was known before and by
whom, what is proved in this work, and what is open. Four cases are told in full: technology shares around 2000, American houses to 2012,
bonds that were too cheap in 2008, and GameStop in 2021. It also shows, in models and for errors that the public cannot see, that correction can stop
altogether; whether absurd prices, which the public can see, arise so is open. No formula in it foretells how large an error will be. We tried one, and it failed.

- **The text:** [`how-wrong/how-wrong-can-a-price-be.pdf`](how-wrong-can-a-price-be.pdf), 72 pages. The question needs no background.
- **Its appendices,** with full statements and proofs of results that are in neither the book, the core text nor
  the new results: [`how-wrong/how-wrong-can-a-price-be-appendices.pdf`](how-wrong-can-a-price-be-appendices.pdf), 43 pages.
- **Claims:** [`how-wrong/claims.json`](claims.json), 278 entries, each marked known (found in print by
  others), ours (proved in this work), argued (a reasoning in words, without a model) or open (not shown by anybody,
  as far as we know). In the text, "documented" means observed in the cases named and "guess" means believed and
  not shown.
- **Sources and check scripts:** [`how-wrong/`](./).
- **What is verified, when and by which AI:** [`verification/ledger/`](../verification/ledger/), begun on 25 December 2026; older verifications are being added.

Companion works. Seven works go further into one question each, an eighth keeps results that found no place in the others, and a record keeps what the text had no room for.

- [*A billion investors*](a-billion-investors.pdf), 89 pages: many investors do not make a price
  right, because what they get wrong together stays in it.
- [*Hard to beat and still wrong*](hard-to-beat-and-still-wrong.pdf), 57 pages: a model in which each
  trader knows a part; each is nearly level with the price, and the price is far from what they know together.
- [*When correction stops*](when-correction-stops.pdf), 84 pages: how the pay for putting prices
  right can fail, for errors that the public cannot see.
- [*What helps*](what-helps.pdf), 37 pages: who pays whom for bringing a wrong price back, and
  remedies that work against themselves.
- [*Who wins, and what can be seen from outside*](who-wins.pdf), 47 pages: limits on gains, and what
  prices and orders can and cannot show about the error.
- [*When the terms change*](when-the-terms-change.pdf), 75 pages: what is left of a price's error when those who correct it pay
  for their means on other terms than a rent committed in advance.
- [*How long can a mistake last that everybody sees?*](how-long-can-a-mistake-last.pdf), 59 pages, new in `v43.0`:
  gaps that the public can compute, when the mistake behind them fades by itself; more money for correction makes such a gap smaller or leaves it as it is, but it can make it close more slowly.
- [*Results kept from the workshop*](results-kept-from-the-workshop.pdf), 78 pages, new in `v43.0`:
  proofs, tables and computed results that found no place in the other works.
- [*The record*](the-record.pdf), 63 pages: cases with numbers and sources, open questions, and
  ideas that were found false, empty or already known.

Second AI readers have read the first six works and the record in parts; not every statement in them has had a second
reading, and they have no claims register. The 125 numbered statements of the two new works, with the evidence for each, are in
[`how-wrong/claims_works.json`](claims_works.json). No human referee has examined any of them. Their sources and check scripts are in
[`how-wrong/works/`](works/).

The proofs were written and checked by AI systems under the direction of the author, who is responsible for
the text. In the text of 72 pages and its appendices, each was checked by a reader other than its own author except one short proof, which is marked; a few steps also with the proof checker Lean.
No human referee has examined them. Where the text says that something was not found in print, it means: not found
in the works that we could read.

The book, its nine parts, the core text and the new results are where they were and whole (with corrections in the book, in all nine parts, in the core text and in the new results). The new text
is an entrance to them and does not replace them.

## Sources

The LaTeX of the text is `crystal.tex` with the chapters `ch01` to `ch12`; that of the appendices is `appendix_main.tex`. Each companion work and the record has a folder in [`works/`](works/), with its programs. The check programs `check_*.py` give the output in [`expected/`](expected/). In [`lean/`](lean/) stands a small Lean project for Appendices A and D. The edition on the title pages comes from `works/common/edition.tex`.
