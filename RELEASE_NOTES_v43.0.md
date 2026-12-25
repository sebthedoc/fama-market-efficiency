# The Price of Being Right, edition v43.0 (25 December 2026)

Edition v43.0 is a large edition. It adds two works beside the six that stand with *How wrong can a price be?*, and it corrects nine numbered statements and four sentences in words that were false as printed.
Six of the statements lacked a condition on what the public may know at the start, among them the short form of Law II in the core text. The full theorem of that law in the book has the conditions.

New works:

- *How long can a mistake last that everybody sees?* (59 pages) is about gaps that the public can compute and that nobody is forced to close, when the mistake behind them fades by itself. More money for correction
  makes such a gap smaller or leaves it as it is, but it can also make it close more slowly. Which of the two happens to the speed depends on what holds the correctors back, their risk or a limit on borrowing. The work also has a case in which nobody comes to
  correct a visible error: when correctors must pay all the time, also while there is no gap, and the bill is above a ceiling. A prediction that was fixed beforehand failed in data on closed-end funds, and the main result has not been tested.
- *Results kept from the workshop* (77 pages) holds finished results that no published text had, or only in part: 60 statements with proofs and 14 computed ones. It is a place to look things up and not a text to read from
  the first page to the last. It claims nothing in it to be new. Among other things it proves the step on which an earlier bound in Part 8 of the book rests, and a sum of causes to which *Hard to beat and still wrong* refers.

Their numbered statements, each with its evidence, are in the new register `how-wrong/claims_works.json`.

False as printed, and corrected:

- Core text, Theorem CC.2, the short form of Law II for one Gaussian value. It let the public know something at the start and did not limit what. If the public is told the path of the value in advance, the error is zero without any trading, and the
  theorem said that it is not. If it is told the path of the noise, the flow can show it the value. The full theorem in the book (Theorem 1.145) has the conditions, and the law stands. The short form now says that the noise must be independent also of what the public knows at the
  start, and that nobody knows later news. Its proof now treats a public that knows something at the start. Theorem CA.2 takes over the words of this theorem and is repaired with it. A condition on news in the conventions now covers the public too.
- Core text, Theorem CC.6, Law II for news with a diffusive part. It lacked the same condition on the noise. Its longer version, Theorem CE.4, has another setting and is not concerned.
- Book, Corollary 2.38(1), on the costs at which exactly one insider enters when signals differ. "If and only if" was false when the cost equals the profit of an entrant, who is then indifferent. Such costs are now left out.
- Book, Proposition 2.16, a test by which a profile of trading rules is recognised as an equilibrium when signals differ. Its conditions let through a profile that is no equilibrium, and for a true equilibrium
  they allowed a wrong value of a deviation. Two conditions are now stronger. The results that use the test meet them, and none of them falls.
- Core text, Theorem C2.2, on the most that trading can earn at a given error, and New results, Theorem N5.10(ii), Theorem N23.1 and Corollary N23.2. All four let the public know something at the start and did not limit what.
  If the public is told a part of the noise in advance, less noise is left for it, and a trader can hold the same error and earn more than the statement allows. What the public knows at the start must tell nothing about the noise and help nobody to foresee the news.
  The core text now says this once for all its sections, in its conventions, and the two sections of the new results say it where they describe their markets.
- Four sentences in words; the theorems that they report are right. The core text, on several traders, spoke of all news that can jump, where the theorem has news with stationary independent increments. *How wrong can a price be?*, Section 2, gave the charge as 2k per unit, where the theorem has the square root of 2k,
  and said that a third of the initial variance remains when a secret comes out on a random day. That holds if the chance that it comes out is the same at every moment as long as it has not come out, and if those who enter do not decide by lot; the record had the sentence on the day too.
  *Who wins*, Section 5, said that there is a least amount that orders must tell the public. That holds if the public sees nothing but the flow of orders.
- New results, Theorem N20.3(i), on a trader who minds risk. It said that in every solution of the first-order condition but one she earns less than zero. That is false: without a pull to the mean,
  with the other quantities equal to 1 and a risk aversion of 8, a second solution earns 1/6. The conclusion stands, that there is only one stationary linear equilibrium. The theorem now gives the right reason, and the proof, which had been silent on this, has it too.
  The half sentence is the same in v41.1 to v42.2.

Also corrected:

- *A billion investors*, the floor under the error of a crowd with a shared mistake (Theorem 5.2). The theorem is right as printed. It assumes that the price moves in proportion to the demand that nobody absorbs, and the short versions of it did not say so.
  A new Lemma 5.3 says what is left without this: the floor holds for every crowd exactly if later units move the price no less than earlier ones, and otherwise in the limit of many small holders.
  The text also says now that the lower bound, too, needs fixed amounts of money and demand that is linear in the mistake.
- *Who wins, and what can be seen from outside*, the table of how long pushes last. The figures 7.5, 4.1 and 1.1 per cent for shares added to the S&P 500 are the gain at its peak, in one version of the source, and not the effect in each decade. The table says so now and gives the
  figures of a later draft.
- The book, on Certificate 8.22: the step from the market to the program for the lower bound 0.0048387 now has a written proof (*Results kept from the workshop*, Proposition 15.1), and it is no longer in the list of open problems. The number itself still rests on the program.
- *How wrong can a price be?*, *Hard to beat and still wrong* and the record: sentences that the new works had made out of date. No theorem here reaches a visible error that lives on mistaken followers. That is still the largest hole.
- Book, Chapter 2, on signals that differ: three proofs had missing steps, which are now written out (Theorems 2.29 and 2.41, Proposition 2.18), and a bound was added in a fourth (Proposition 2.32). The statements are unchanged.
- Book, conditions that were missing in the words of a statement: Theorem 4.172, Proposition 4.183 and Proposition 4.118. A step was added to the proof of Theorem 8.34, and two assumptions of the plan for a test on data are worded more exactly.
- New results, the setting of Theorem N22.3: the condition on the noise was too strong as worded, since it excluded every trader who reacts to past trades. The theorem and its proof are unchanged.
- Book, Proposition 2.40 and Remark 5.46: each now names the conditions of the proposition that it uses.
- Book, after Theorem 2.273: the explanation in words named the wrong condition. The theorem is right.
- Conditions that the proofs use and the words did not have; nobody has shown that the wider wording is false. In the core text, two sentences on a proportional charge now say that the news is Gaussian, and Theorem CC.21 (Theorem N6.5 in the new results) names the start from which an equilibrium exists.
  In *When correction stops* and *Who wins*, the condition that nobody foresees the news now covers the public in its formula too. In *How wrong can a price be?*, Section 4, news in independent steps now has a law that does not change over time.
- Book, Part 4: the tenth decimal of one computed constant (1.0866895759, printed as 1.0866895757).
- Two unclear wordings, in the book (trading in the example with a fixed value is free) and in *Who wins* (a theorem on learning needs more conditions than a normal value).

The new works and the corrections were written by AI and read by other AI readers. What has been read, when and by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger). No human referee has examined the work.

Files. The names keep the version in which a file first appeared, so that addresses do not break; the title pages of the works, the core
text and the new results say in which editions a text was corrected; those of the book and its parts do not. New: `how-long-can-a-mistake-last-v43.0.pdf`, `results-kept-from-the-workshop-v43.0.pdf`. Rebuilt with corrections: `how-wrong-can-a-price-be-v42.0.pdf`, `a-billion-investors-v42.0.pdf`, `hard-to-beat-and-still-wrong-v42.0.pdf`, `when-correction-stops-v42.0.pdf`, `who-wins-v42.0.pdf`, `the-record-v42.0.pdf`, `the-price-of-being-right-v41.0.pdf`, `the-price-of-being-right-v41.2-core-text.pdf`, `the-price-of-being-right-v41.2-new-results.pdf`, `the-price-of-being-right-v41.0-part2.pdf`, `the-price-of-being-right-v41.0-part4.pdf`, `the-price-of-being-right-v41.0-part5.pdf`, `the-price-of-being-right-v41.0-part8.pdf`, `the-price-of-being-right-v41.0-part9.pdf`.

The same files as in v42.2: `how-wrong-can-a-price-be-v42.0-appendices.pdf`, `what-helps-v42.0.pdf`, `when-the-terms-change-v42.0.pdf`, `the-price-of-being-right-v41.0-part1.pdf`, `the-price-of-being-right-v41.0-part3.pdf`, `the-price-of-being-right-v41.0-part6.pdf`, `the-price-of-being-right-v41.0-part7.pdf`.

The place to start is still *How wrong can a price be?* (71 pages, with 43 pages of appendices).
arXiv ([arXiv:2612.40434](https://arxiv.org/abs/2612.40434)) holds the earlier edition v40.1; later editions are on GitHub and Zenodo.

| Asset | Pages | Bytes | SHA-256 |
|---|---:|---:|---|
| `how-wrong-can-a-price-be-v42.0.pdf` | 71 | 723,693 | `2277fef4a88832d4d7fd1cbf36b41738f3629582f06da2402aecd25e4ba3c225` |
| `how-wrong-can-a-price-be-v42.0-appendices.pdf` | 43 | 613,534 | `81e7c3c9442c9dcdd1f937299bbb7745e3497c56a7ecd6bb10773851a472caeb` |
| `a-billion-investors-v42.0.pdf` | 89 | 924,472 | `a016c09f9a5a95c735d464ff6d93d4128b21b2efdd0a594fd802634dd3e2d97c` |
| `hard-to-beat-and-still-wrong-v42.0.pdf` | 57 | 712,105 | `f1e659b3920a2dbf2dabbcb0fb645979a40d414394ca0ca66e026548aad781ba` |
| `when-correction-stops-v42.0.pdf` | 84 | 901,963 | `a6e3323f4c0fceb9d57fd7839bf5c9a77d5b30b73e5f7ae6ead1cb11fdf8619a` |
| `what-helps-v42.0.pdf` | 37 | 542,986 | `160cf1693dd5844b07080f58fc8b0d7f338686651fc50d6691832a7f60651239` |
| `who-wins-v42.0.pdf` | 47 | 638,632 | `5d49cf898d62c17484c13e0aca236a653fdafac358e3b49cbae86d6494c46151` |
| `when-the-terms-change-v42.0.pdf` | 75 | 827,029 | `1dcc1e50c79095a92cb72eb0fef10a168f0a14f276849ab74b3a2eea9b427a51` |
| `how-long-can-a-mistake-last-v43.0.pdf` | 59 | 693,397 | `d1558438a71bb16e416462b4c07d970fc0d346cc6d2cd881cb6ad2b83cd87694` |
| `results-kept-from-the-workshop-v43.0.pdf` | 77 | 877,391 | `43079643ecf2ca86f3ea308ef593a22506dfb38afd04bdeb37649dd721a491f7` |
| `the-record-v42.0.pdf` | 63 | 577,192 | `d09cba1548df286562e57866dae8c419f59a0ca1c35382b4338fd4b42649869b` |
| `the-price-of-being-right-v41.0.pdf` | 1317 | 7,891,765 | `edc66ba097a4f55ee4df93c1136d7f27f4c981ed534d483f21ee4430807b8e14` |
| `the-price-of-being-right-v41.2-core-text.pdf` | 91 | 886,277 | `4ca5d303886315a42cd2f85053880c3d6a531cecaa55ea7a8d348fe6ec6baea2` |
| `the-price-of-being-right-v41.2-new-results.pdf` | 222 | 1,755,719 | `bfda5e3c1b26f11c67d378509287e726abe398ee95fab4c865264f21df8fd136` |
| `the-price-of-being-right-v41.0-part1.pdf` | 220 | 1,754,071 | `56348e7eb91a6eae1b6ce6c7c57f50784370ea8575d89bdc359a84b89fcead7e` |
| `the-price-of-being-right-v41.0-part2.pdf` | 258 | 2,041,511 | `f619ba17ac758685343629ffbc0d56169058ecfdbd82d3f4addf23f09635a920` |
| `the-price-of-being-right-v41.0-part3.pdf` | 125 | 1,235,186 | `3d794780e823fa2245a3a9bdbf3b82a8be836da634fb2d24f7258b2daa6bd9c5` |
| `the-price-of-being-right-v41.0-part4.pdf` | 166 | 1,469,352 | `3c2d46e6a83377c249d99868971b19ed1c3f0ca460a2c1920c11c5aaa804c895` |
| `the-price-of-being-right-v41.0-part5.pdf` | 259 | 1,959,315 | `7901a9aa3d6189a93110fd93c9c956aee56e443c0ad7eb2feb211105d2fa0a9f` |
| `the-price-of-being-right-v41.0-part6.pdf` | 77 | 856,553 | `3c68d2ec9523e3b740a3f65d44420a8a69e304117dc07ca5bb38515eb89324c7` |
| `the-price-of-being-right-v41.0-part7.pdf` | 31 | 552,142 | `d22e0ba3e38313080fb6005646ff8d85a337799512e4bc9e5ede266c2524e012` |
| `the-price-of-being-right-v41.0-part8.pdf` | 125 | 1,239,761 | `4ef39ee5dfea2dc15615959099d4b805a5d3b6e440f42d099b33069f41696b93` |
| `the-price-of-being-right-v41.0-part9.pdf` | 56 | 733,502 | `ede1ab7071b3a3562bbd8cd6941c8dbb12c0988b0b9836b0d1d665abac7c4fab` |

Registers: `how-wrong/claims.json` (277 entries), `how-wrong/claims_works.json` (125 statements of the two new works) and `claims_v412.json` (136 statements of the core text, 230 of the new results).
The version DOI of v42.2 is `10.5281/zenodo.25626102`; Zenodo assigns that of v43.0 after the release. The concept DOI
`10.5281/zenodo.25565264` resolves to the latest archived edition.
