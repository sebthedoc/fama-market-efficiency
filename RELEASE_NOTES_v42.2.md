# The Price of Being Right, edition v42.2 (25 December 2026)

Edition v42.2 is a small edition. It corrects a theorem of the core text and a proposition of *What helps* that were false as printed, and a few smaller things.

The theorem. Theorem C9.1 of the core text is about traders who must first learn the value and then trade on it. Both of its parts were
false as printed, each for a missing condition. The words are the same in v41.2, v42.0 and v42.1.

- Part (ii) speaks of "a steady stream of data of constant precision". It did not say that the precision must not be drawn by lot at the start.
  An example: the value reverts at the rate 1. With chance 1/2 the traders learn at the rate 1 and their orders tell the public as much; otherwise both
  rates are 0.001. The share of the variance that reaches the price is 0.125, and the theorem allowed at most 0.111 for these mean rates. For a
  precision that is one fixed number it holds.
- Part (i) says that it holds "for any way of learning". Its section did not say that the traders must not learn news before it comes
  (Section C1 says it for the market in general). If they can, they may send a coded summary ahead. In an example the error is 0.28, and the theorem said that it is at least 0.51.

The full version was right. It stands in New results (Theorem N17.3 and Corollary N17.1), with both conditions and the proofs, and in the
appendix of the core text (Theorem CC.49 and Corollary CC.50). The short version in Section C9 of the core text had lost them, and so had short repeats in other works (below). No result is withdrawn.

*What helps*, Proposition 7.1, was also false as printed. It needs an income that is not negative, and it did not say that the orders are those of
the only trader or of all correctors together. Appendix E of *How wrong can a price be?* has the first condition since v42.1.

Also corrected:

- Core text, the list of laws: the sentence on Law III said more than its theorem. That exactly one trader enters needs, besides the conditions that were there, that entry is seen by all and not random.
- Core text, Theorem C3.1 and the setting of the results on the total cost, with the same setting in New results: the noise must be independent of the value and of what
  the trader knows, both taken together. The old words could be read as two separate conditions, which are not enough. The same words were made plain in two more settings.
- Core text, Law III (Theorem CC.3): the proof now names the step that shows that three or more do not enter, and the date is said to be independent of the value.
- *What helps*, Theorems 9.1 and 9.2: the belief from which the market starts is now named. One number in the example is 0.608 and not 0.609.
- *Hard to beat and still wrong* (Section 11) and *How wrong can a price be?* (chapter 4) repeat the theorem on learning in short. They now name the conditions that were missing there.
- The record, the opening of its open questions: where several kinds of people are named who could settle a question, the text before does not always say whether one of them is enough. The old
  sentence said that it does. A short entry on learning now names the condition on the precision.
- *How wrong can a price be?*, chapter 4: one large corrector leaves less "than many small ones" if the fear of risk is strong; the comparison was missing. Appendix B: neither the amount
  of capacity nor who rents it may be drawn by lot; the second was not said.
- New results, on knowing the value ahead: the text now says that the bounds for news in steps at known dates are not proved there.
- *A billion investors*, on index funds: the text now says what the answer leaves out. A published estimate finds that passive investing has made the
  demand for single shares less elastic.

The faults were found by AI readers who had not written the texts, and the words of most corrections are theirs. What has been read, when and by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger). No human referee has examined the work.

Files. The names keep the version in which a file first appeared, so that addresses do not break; the title pages say in which
editions a text was corrected. Rebuilt with corrections: `how-wrong-can-a-price-be-v42.0.pdf`, `how-wrong-can-a-price-be-v42.0-appendices.pdf`, `a-billion-investors-v42.0.pdf`, `hard-to-beat-and-still-wrong-v42.0.pdf`, `what-helps-v42.0.pdf`, `the-record-v42.0.pdf`, `the-price-of-being-right-v41.2-core-text.pdf`, `the-price-of-being-right-v41.2-new-results.pdf`.

The same files as in v42.1: `when-correction-stops-v42.0.pdf`, `who-wins-v42.0.pdf`, `when-the-terms-change-v42.0.pdf`, `the-price-of-being-right-v41.0.pdf`, `the-price-of-being-right-v41.0-part1.pdf`, `the-price-of-being-right-v41.0-part2.pdf`, `the-price-of-being-right-v41.0-part3.pdf`, `the-price-of-being-right-v41.0-part4.pdf`, `the-price-of-being-right-v41.0-part5.pdf`, `the-price-of-being-right-v41.0-part6.pdf`, `the-price-of-being-right-v41.0-part7.pdf`, `the-price-of-being-right-v41.0-part8.pdf`, `the-price-of-being-right-v41.0-part9.pdf`.

The place to start is still *How wrong can a price be?* (71 pages, with 43 pages of appendices). The larger corrections to v42.0 are in the
[release note of v42.1](https://github.com/sebthedoc/the-price-of-being-right/blob/main/RELEASE_NOTES_v42.1.md).
arXiv ([arXiv:2612.40434](https://arxiv.org/abs/2612.40434)) holds the earlier edition v40.1; later editions are on GitHub and Zenodo.

| Asset | Pages | Bytes | SHA-256 |
|---|---:|---:|---|
| `how-wrong-can-a-price-be-v42.0.pdf` | 71 | 720,528 | `a9a3e03aaf6a1a1a0155a9af0c7a15c0c5c9daa3ddaa6fbb374ac244e9c472ec` |
| `how-wrong-can-a-price-be-v42.0-appendices.pdf` | 43 | 613,534 | `81e7c3c9442c9dcdd1f937299bbb7745e3497c56a7ecd6bb10773851a472caeb` |
| `a-billion-investors-v42.0.pdf` | 88 | 917,530 | `6203d3d5287ba4c5c2413a8fa89d92e3769c586d636e68e51d6b7b22c3093c3d` |
| `hard-to-beat-and-still-wrong-v42.0.pdf` | 57 | 711,843 | `307084479aea4e8b36e9c03ca105fc0640fd73b37c558a01224dfb8997696a92` |
| `when-correction-stops-v42.0.pdf` | 84 | 901,621 | `689fa62cbe941121202e3139cdbca43f50058ac662a72f3512ba5dddad0891ed` |
| `what-helps-v42.0.pdf` | 37 | 542,986 | `160cf1693dd5844b07080f58fc8b0d7f338686651fc50d6691832a7f60651239` |
| `who-wins-v42.0.pdf` | 47 | 638,038 | `ea8ef32c31cc2de24154d9fc415f0cc55f3e76e4461d5225a24dbe054531d3be` |
| `when-the-terms-change-v42.0.pdf` | 75 | 827,029 | `1dcc1e50c79095a92cb72eb0fef10a168f0a14f276849ab74b3a2eea9b427a51` |
| `the-record-v42.0.pdf` | 62 | 575,019 | `b0fb2d55d2668af4f33e741b6d21d80c477f3ac91df6f98d8b1f29a578f789c8` |
| `the-price-of-being-right-v41.0.pdf` | 1317 | 7,886,883 | `51ec464baa3e48c833c88be2458c3fd0fd3cd79556ff657725f48393afb52aef` |
| `the-price-of-being-right-v41.2-core-text.pdf` | 91 | 884,908 | `fcd5a8b60a6022e630692bbfc794c08f154bb975b698dedacabc868eb81425b3` |
| `the-price-of-being-right-v41.2-new-results.pdf` | 222 | 1,753,982 | `0445bac805ad7f5325dec66cb563c1364da35797fe3ff85bfa0e1ac48082981d` |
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
corrections. The version DOI of v42.1 is `10.5281/zenodo.25625418`; Zenodo assigns that of v42.2 after the release. The concept DOI
`10.5281/zenodo.25565264` resolves to the latest archived edition.
