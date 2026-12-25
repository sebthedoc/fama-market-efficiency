# The Price of Being Right, edition v42.1 (25 December 2026)

Edition v42.1 holds corrections to v42.0, one new proposition with its proof, and two short proofs on capacity drawn by lot. No result is withdrawn.

What was missing. Many statements speak of an amount of trading capacity that is fixed in advance, for good. They did
not say that the amount must not be drawn by lot at the start. A lot is also "fixed for good", and with it these
statements fail. An example: news is Gaussian, noise and news have the strength 1, the value reverts at the rate 1/2, and
twice the rent is 0.8. The error 0.8 was said to cost at least 0.447. Rent with chance 0.4, then hold the error at 0.5,
and otherwise rent nothing: the mean error is again 0.8, and the mean bill is 0.358.

These 15 statements were false in v42.0 as worded. Each now says "not drawn by lot":

- *How wrong can a price be?*, appendix B: Theorem B.2(iii), the last sentence of Proposition B.5(i), Proposition B.6(ii).
- Core text: the sentence on renting in advance after the definition of the worth of an error, and step 0 of the ladder of the four laws.
- New results: Proposition N7.8(iii), Theorem N16.2(iii), Proposition N16.3, Proposition N16.6(i), Remark N29.2, Theorem N30.4(ii).
- The book and its Part 1: the sentence on the least cost of an order process where the contract decides which norm of the order is charged.
- *Hard to beat and still wrong*: the setting of Theorem 9.2. *Who wins, and what can be seen from outside*: Proposition 11.3. *When the terms change*: Theorem 4.2(i).

A second gap, in *When correction stops*. Its section on what the payers can be made to pay lets the public see reports besides the order flow. Lemma
2.4 and Theorems 3.1, 4.1 and 4.2 need a public that sees only the flow, and so do most of Proposition 3.2 and the part of
Theorem 5.2 that says that the bound can be earned. They did not say so, and as printed they were false. An example: with one unit of capacity,
volume and news, the rate 1/2, and a public report of rate 1, the error is 0.5 and the loss 0.5; the lemma gives 0.618 for the error. One sentence now
says what the public sees. Appendix F of *How wrong can a price be?* states these results with the right condition.

More statements that were false as printed, most of them for one missing condition:

- *How wrong can a price be?*, appendix A: if only the hopeful can hold, the price need not lie within the range of the holders' opinions. The old sentence said that it does.
- *A billion investors*, the remark before Theorem 7.2: it said that with a positive supply more correctors come. That at least as many come is shown if the shared mistake is zero on average; if it is not, fewer may come. The theorem stands.
- *When the terms change*, Proposition 3.4 (rent in advance) needs a stationary error, or a lease for good that starts at the first date. The last sentence of Proposition 3.3 needs such a lease.
  The remark after Proposition 4.1 needs a public that starts with a normal belief.
- *Hard to beat and still wrong*, introduction: the floor for divided knowledge is proved for parts of normal news with one rate of return, and it grows in proportion to the number of parts only if the parts are equal
  (Section 7 said so without this condition too). Its setting did not say that the noise is independent of the private coins and of what the public knows at the start.
- *When the terms change*, introduction: the error under hire on demand is the one given there only if trading costs grow with the square of the order.
- *A billion investors*, Section 12: in the case given there, the share of money behind models at which the floor doubles exists only if the mistakes of two users of models are at least four times as correlated as those of two people.
- *Hard to beat and still wrong*, on few rivals: the formula for a sole corrector is exact and not "rougher" at a high rent, and many parts do not by themselves favour the single person.
- *Who wins, and what can be seen from outside*: the sentence after Proposition 3.4 on the least size of hidden orders, and the one that says that
  the simple rule takes in exactly the ceiling, need a public that learns from the flow alone.
- *Who wins, and what can be seen from outside*: the abstract and Section 11 said that one must know a range for the value to limit the error of a price from outside. Knowing how much the value can vary is enough, if the price is fair. The table of what follows took it as a sign of informed traders that price and orders move together; that needs a fair price.
- *What helps*, Proposition 8.5: a trader who must pay a share of her gains corrects only if the share stays below a limit (0.955 in an example with a rent of
  0.001); above it nobody corrects. The same limit was missing for a levy on capacity. Corollary 8.6: with few traders a share brings the best error only if the payers can bear the loss.
- *How wrong can a price be?*, Proposition E.3 (appendix E) needs a revenue that is not negative. Chapter 5 said that the public stops answering orders once nobody corrects; at the first
  border it does not, and those who trade have left. It also said that learning the number of correctors was computed for correctors who look ahead; it was not.
- The record: the answer on when nobody corrects at all, and two sentences on a market that must pay for truth, hold only if nothing outside shows the value;
  the error of one third needs a fact that comes out on a random day; and the record said of the present book what is true only of the arXiv version.

Not proved as worded, and now said with the missing assumption or left open: *A billion investors*, Proposition 11.4(c), Corollary 11.5 and Proposition 11.6
(correctors do not use what earlier prices and settlements show about the present error); *When the terms change*, the sentence on leases of a length
in between; the record, the sentence on a value that never returns to a mean.

In ten more places the statement is not shown without the condition for news that is not Gaussian, and we know no
counterexample. They have the same words now: five in the new results (Proposition N7.8(iv), Theorem
N11.3(iii), the answers at the start of the section on the total cost, and two readings of Law I), two in the book, two in
its Part 1 (the assumptions on capacity), and the terms of reference of *When the terms change*.

What stands. For Gaussian news with one rate of return and a price that is the best estimate, the floor of twice the rent
on the mean error holds with a lot too. The proof is in the new results, after Proposition N16.6.
A lot drawn in private is in the long run never better than the same lot drawn in public (also there).

Also corrected:

- New results, Proposition N16.6(i): "Nothing else is wasted" is now a statement about capacity that is one number.
- New results, on knowing the value ahead: the sentence "We do not know the greatest revenue with foresight" was out of date.
  For news that comes evenly in time there is no greatest revenue, and the effort grows without limit too. This is the added
  Proposition N31.13, with its proof.
  The sentence beside it on news in independent steps is right for normal steps and false for some others; it now says normal steps.
- New results, Theorem N29.1(iii): it no longer asks that the ceiling be finite, and the proof has the missing case.
- *How wrong can a price be?*, chapter 4, and the record: one corrector who counts her own effect on the price does not
  "mostly" leave a smaller error than many small ones. She does if the fear of risk is strong; if it is weak she leaves a larger one (computed, not proved).
- The record: an old sentence on markets with a buyer of all parts was still there after its correction elsewhere; the
  sentence that explains who could take a question up had lost its middle; and it no longer calls a question on capped orders wholly open.
- Appendix B: exact equilibria with rent and a finite number of traders were listed as not shown. For the quadratic cost, rent in advance and
  free entry at every scale there is none in which finitely many traders, at least one, rent and do not lose together (*When the terms change*, Proposition 3.3).
- *When correction stops*, Proposition 2.3: a condition was missing. The orders of each payer, and not only their
  sum, must tell nothing to somebody who knows the value.
- *When correction stops*, small numbers: three upper bounds were rounded down (0.52, 0.27 and 0.08 are now 0.53, 0.28 and 0.083), a limit
  is 0.2115 and not 0.2114, and a sentence on when small correctors get below a small error now says that they must hold almost nothing together.
- Said too widely or too narrowly, and now with the case for which it is shown: paying a trader for accuracy (chapter 6), two sentences in appendix B on which errors are possible,
  one in chapter 2 on the same, one in chapter 4 on the best linear rule, one in appendix F on a single corrector, the abstracts of *What helps* and *Hard to beat and still wrong*, a sentence on the last day in *When the terms change*, the table at the end of *When correction stops*, and, in the record, twice the rent under free entry with fear of risk.
- The book, its nine parts: the sheet of assumptions says that noise is independent of what the traders learn other than from the flow.
- Smaller: a condition for a simulation (*A billion investors*), five numbers in the check program of appendix D, one number in its table (0.50 and not 0.51, also in *A billion investors*), a word in a proof and a definition
  (*Hard to beat and still wrong*, appendix C), 1.162 is 1.163 in the table of the two-state game (book), the words on one credit and on Law I in the introductions of Parts 4 and 1,
  the start in the proof of Proposition N31.13, and, in Section 10 of *A billion investors*, the effect of money that comes into the market: the range of 3 to 8 per cent was credited to the wrong source and is gone, and the text says that the size is debated.
- *Hard to beat and still wrong*, on the sum of errors: it pointed to a proof that is not printed anywhere. It now says so.

The 25 places and the words for them come from one AI reader. The added proposition and the proof for lots were each read by an AI reader that had not
written them. Most of the other corrections come from AI readers who went through the repaired statements and the running text. Which of the changed places have had a reading by a reader that did not write them is said in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger). No human referee has examined them.

Files. The names keep the version in which a file first appeared, so that addresses do not break; the title pages of the
works, the core text and the new results say that they were corrected. Rebuilt with corrections: `how-wrong-can-a-price-be-v42.0.pdf`, `how-wrong-can-a-price-be-v42.0-appendices.pdf`, `a-billion-investors-v42.0.pdf`, `hard-to-beat-and-still-wrong-v42.0.pdf`, `when-correction-stops-v42.0.pdf`, `what-helps-v42.0.pdf`, `who-wins-v42.0.pdf`, `when-the-terms-change-v42.0.pdf`, `the-record-v42.0.pdf`, `the-price-of-being-right-v41.0.pdf`, `the-price-of-being-right-v41.2-core-text.pdf`, `the-price-of-being-right-v41.2-new-results.pdf`, `the-price-of-being-right-v41.0-part1.pdf`, `the-price-of-being-right-v41.0-part2.pdf`, `the-price-of-being-right-v41.0-part3.pdf`, `the-price-of-being-right-v41.0-part4.pdf`, `the-price-of-being-right-v41.0-part5.pdf`, `the-price-of-being-right-v41.0-part6.pdf`, `the-price-of-being-right-v41.0-part7.pdf`, `the-price-of-being-right-v41.0-part8.pdf`, `the-price-of-being-right-v41.0-part9.pdf`.

The place to start is still *How wrong can a price be?* (71 pages, with 43 pages of appendices). What was new in v42.0 is in
[its release note](https://github.com/sebthedoc/the-price-of-being-right/blob/main/RELEASE_NOTES_v42.0.md).
arXiv ([arXiv:2612.40434](https://arxiv.org/abs/2612.40434)) holds the earlier edition v40.1; later editions are on GitHub and Zenodo.

| Asset | Pages | Bytes | SHA-256 |
|---|---:|---:|---|
| `how-wrong-can-a-price-be-v42.0.pdf` | 71 | 720,443 | `62b1754f24ddffcba7784943980823d9e7c28964fe8ae0e21cbc4f55417616c3` |
| `how-wrong-can-a-price-be-v42.0-appendices.pdf` | 43 | 613,450 | `5abb81da828141b04f8ae0f72862417b75664651a218ca510e90e91e7734c945` |
| `a-billion-investors-v42.0.pdf` | 88 | 916,595 | `45cdffb0d075ee358a90f5e92cf128743f805bbfdab51802a75e4b17fbed9ec2` |
| `hard-to-beat-and-still-wrong-v42.0.pdf` | 57 | 711,573 | `b2ca85fe9edef80b913727dee035195055f6436ca045b672d74ffc9c951f2e35` |
| `when-correction-stops-v42.0.pdf` | 84 | 901,621 | `689fa62cbe941121202e3139cdbca43f50058ac662a72f3512ba5dddad0891ed` |
| `what-helps-v42.0.pdf` | 37 | 542,145 | `d7ae14f595fe55c3374e229cb72a99dbc5e298b52f3b8d54995e41756afbe799` |
| `who-wins-v42.0.pdf` | 47 | 638,038 | `ea8ef32c31cc2de24154d9fc415f0cc55f3e76e4461d5225a24dbe054531d3be` |
| `when-the-terms-change-v42.0.pdf` | 75 | 827,029 | `1dcc1e50c79095a92cb72eb0fef10a168f0a14f276849ab74b3a2eea9b427a51` |
| `the-record-v42.0.pdf` | 62 | 574,960 | `5cbcae33f4b5c9620a50d45425cc8e4e0f9dd874534942f8cec38794a61017b6` |
| `the-price-of-being-right-v41.0.pdf` | 1317 | 7,886,883 | `51ec464baa3e48c833c88be2458c3fd0fd3cd79556ff657725f48393afb52aef` |
| `the-price-of-being-right-v41.2-core-text.pdf` | 91 | 884,482 | `f49cdbc62675b16c5a610e88cdc2a4708fa9044c1a1d38a2c3b741ff3b98cbe8` |
| `the-price-of-being-right-v41.2-new-results.pdf` | 222 | 1,753,918 | `417c8e905696b209e59cc08e35d26a521ee88e565aa94fd74c0cc8ab605a8501` |
| `the-price-of-being-right-v41.0-part1.pdf` | 220 | 1,754,071 | `56348e7eb91a6eae1b6ce6c7c57f50784370ea8575d89bdc359a84b89fcead7e` |
| `the-price-of-being-right-v41.0-part2.pdf` | 258 | 2,038,230 | `583cbb5cc0462c26f26cd399d73a39193b99048a7ba0a1922e50d509b51bcdeb` |
| `the-price-of-being-right-v41.0-part3.pdf` | 125 | 1,235,186 | `3d794780e823fa2245a3a9bdbf3b82a8be836da634fb2d24f7258b2daa6bd9c5` |
| `the-price-of-being-right-v41.0-part4.pdf` | 166 | 1,469,100 | `00cbdb883552588da002ff4af1ded8264b436d7f6c3b1de20f682db3c40bbb2c` |
| `the-price-of-being-right-v41.0-part5.pdf` | 259 | 1,959,290 | `ecaeeaa9dddb53c4f2a0a370188952cb505ec23a2db418269c639b6b98051177` |
| `the-price-of-being-right-v41.0-part6.pdf` | 77 | 856,553 | `3c68d2ec9523e3b740a3f65d44420a8a69e304117dc07ca5bb38515eb89324c7` |
| `the-price-of-being-right-v41.0-part7.pdf` | 31 | 552,142 | `d22e0ba3e38313080fb6005646ff8d85a337799512e4bc9e5ede266c2524e012` |
| `the-price-of-being-right-v41.0-part8.pdf` | 125 | 1,239,139 | `73fcfb2854b6ba3e020ff2a4285227c96af7bb86101fc53118d4f203de267aea` |
| `the-price-of-being-right-v41.0-part9.pdf` | 56 | 733,036 | `8a5ae3c0f698597bf30a6553958a76e1a37f4df2b74a1a337b1672470eeabdb5` |

Registers: `how-wrong/claims.json` (276 entries) and `claims_v412.json` (136 statements of the core text, 230 of the new results) follow the
corrections. The version DOI of v42.0 is `10.5281/zenodo.25623323`; Zenodo assigns that of v42.1 after the release. The concept DOI
`10.5281/zenodo.25565264` resolves to the latest archived edition.
