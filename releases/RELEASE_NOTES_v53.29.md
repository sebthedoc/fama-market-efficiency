# The Price of Being Right, edition v53.29 (26 December 2026)

Edition v53.29 settles eight more questions that other researchers left open in print, and a part of two others: on trading costs that keep a market calm, on the price before the opening, on screening by refusals at random, on how trades move a price, on a reserve behind bets on rare events, on an adviser who limits how often to say yes, on the order in which experts vote, on the talk that serves a listener best, on the cost of information, and on market makers who quote at random. Lean has checked the statement of each answer.

- *Trading costs that keep a market calm* (Cordoni and Lillo, equation (14) on page 30 of arXiv 2004.03546v4). The formula that the authors conjectured is right: the largest trading cost that is ever needed is a quarter of the largest eigenvalue of the cross-impact matrix times the number of traders less one. It also follows from two published results taken together. The way from the game to the equations is the authors' and is not in Lean.
- *The price before the opening* (Medrano and Vives, 2001, page 243). As the authors expected from simulations, a longer trial phase before the opening does not bring the price to the true value once an informed trader who acts strategically takes part: however many rounds there are, the price learns only a limited amount. This holds in every linear equilibrium with market orders. The bound does not say whether there is one. The same bound holds when traders submit demand schedules, which the authors state without proof. Lean starts from the authors' equations for an equilibrium.
- *Screening by refusals at random* (Lovén and Tarkoma, 2026, page 23 of arXiv 2605.07671v4). When the wish to be approved outweighs the cost of exaggerating, the rule of the paper, which keeps out nearly all bad projects, is never the best: in every case of this kind some rule that lets a few of them pass gives more. Which rule is best stays open.
- *How trades move a price* (Çetin and Lin, 2026, page 20 of arXiv 2607.04221v1). The exponent that says how the price reacts to larger orders is fixed: the authors' equations for it never have more than one solution, and they have exactly one whenever two or more informed traders are possible. The authors wrote that this is not established in full generality, and assumed it; they did not call it an open question. Whether the market has only one equilibrium is another question and is not covered.
- *A reserve behind bets on rare events* (Li, Chaliasos and Xu, 2026, page 9 of arXiv 2611.41626v1). One reserve can back claims on many independent markets, and the authors showed that the claims can grow like the square root of the number of markets. They cannot grow faster, however they are spread. This is for markets with the same chance, with the chance and the allowed risk levels fixed. The formula for the reserve is taken from the paper.
- *An adviser who limits how often to say yes* (Wang, 2026, pages 29 and 34 of arXiv 2610.33390v4). Limits that look back over a finite record cannot always bring the adviser as near as one likes to the best possible result. In one example every such rule, however long its record, stays at least one fortieth of a unit below the limit of four ninths. Which rule is best stays open.
- *The order in which experts vote* (Alpern and Chen, 2021, Conjecture 1 of arXiv 2006.14045v2). With five voters another order can give a slightly higher chance of a right majority than the order that the authors propose. The gain in our example is about 0.000014. For three voters the authors' order is the best, as they proved. We have read the arXiv version, not the text of the journal.
- *The talk that serves a listener best* (Babichenko, Talgam-Cohen, Xu and Zabarnyi, 2024, page 28 of arXiv 2311.09011v2). No fast method finds an equilibrium of cheap talk in which the listener gets within 1/7620 of the most that is possible, unless P equals NP. Lean checks the step from a known hard problem to the game. That this problem is hard is cited.
- *The cost of information, a part* (Bloedel, Denti and Pomatto, 2026, page 7 of arXiv 2510.03482v2). The authors asked how two classes of information costs are related. Neither contains the other, also among continuous costs, and the two share more than the family known before. One direction follows already from an example of the authors. Which costs lie in both stays open.
- *Market makers who quote at random, a part* (Onger and Foscari, 2026, page 11 of arXiv 2610.30891v1). If only one middle price fits the values of the asset, equilibria in which market makers quote at random or follow a common signal bring nothing new: the best quotes are almost surely those of the equilibrium without chance, for any number of makers. If several middle prices fit, the question stays open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## Files

Corrected: none. New: none. The other files are those of v53.28, unchanged; the title page of a text names the edition in which its file was built.

The place to start is the *Introduction* (23 pages). *How wrong can a price be?* (73 pages, with 43 pages of appendices) is longer. The way through all texts, chapter by chapter, is `monograph/README.md`.
arXiv ([arXiv:2612.40434](https://arxiv.org/abs/2612.40434)) holds the earlier edition v40.1; later editions are on GitHub and Zenodo.

| Asset | Pages | Bytes | SHA-256 |
|---|---:|---:|---|
| `how-wrong-can-a-price-be.pdf` | 73 | 734,585 | `e13b28124841e0d92b31c3a72b0b545525394d370e2b9def9f48efb4ee9105dc` |
| `how-wrong-can-a-price-be-appendices.pdf` | 43 | 614,138 | `22a8e458141190c7127a36b1a851c7a0f9032418ad7236a8fd6b4857ac38fb3f` |
| `introduction.pdf` | 23 | 506,845 | `1b42d24f84552653c83f0674119fd60fbfb8bf87580e1c152916a74fcf111bc7` |
| `what-keeps-prices-right.pdf` | 38 | 551,761 | `b6272a5f56a629ab4ca9af2d10d2bf696f8efe7932684aa23e2c0d977c5aa6f2` |
| `how-prices-go-wrong.pdf` | 31 | 459,202 | `bee95e2a63fd87b5d7f922409452b48820d90e9951ec061e392f3703377d0144` |
| `why-correction-fails.pdf` | 42 | 448,792 | `400431545c5f12140a4774edcd34bfaffbe2d55dd9047b74bfbefbcb76935d8a` |
| `the-size-of-the-error.pdf` | 49 | 607,213 | `f6657b2b10070643e3f6a2414469693e4317a856712339f7c358a65e04a43540` |
| `how-long-errors-last.pdf` | 38 | 462,347 | `1307e54eddc8ffe44bea471226ae7ae73be5e4b763a2a7b3033db60a9a4bef19` |
| `the-right-price.pdf` | 29 | 424,469 | `da1fc8ba721076c785dd37c2354452e3f66b659058c3c5e83b05ac8915c854b1` |
| `seeing-a-wrong-price.pdf` | 33 | 461,822 | `4694b2a1434c5bc3cda4daa456e907f5ac1ee3bef1c38d32de647352123d5afe` |
| `a-billion-investors.pdf` | 90 | 930,754 | `fe164a1f3622a6cef60e9cc154b0e81c493449db20697f8cbcf659e74e6b6164` |
| `hard-to-beat-and-still-wrong.pdf` | 57 | 712,667 | `1fa51de5061dc57a4bc7e4579ac23fc431974377178e57029837b97f3f8d48db` |
| `when-correction-stops.pdf` | 85 | 904,209 | `b217d4792038b12927a07b19fff2a3e2dd54c302251a096ed6ed74ad77085ad2` |
| `when-correctors-end-their-own-pay.pdf` | 12 | 357,777 | `d00ebe43b7a001eb2b95b7f29c28cc35293c5b2bf6168f2acf4a7e6b6c93d5c7` |
| `what-keeps-an-error-alive.pdf` | 33 | 488,924 | `ef9b305af614a6ca6574871b18c375196ea7d9bca1f5bff2776ac968d733db83` |
| `can-more-correction-keep-a-price-wrong.pdf` | 16 | 336,055 | `7f180e506d2acee1732a351ca85dc9cc1aedfa091701a45b138b04f9e9a8cf5e` |
| `when-does-a-wrong-price-last.pdf` | 34 | 510,011 | `639f86ff582dcb73cae32d749426936edd8b9dc88e1aadeb0d085534ee5ad0be` |
| `who-stays-to-correct.pdf` | 5 | 251,331 | `3c9c7ec77554fc40e3c86a19a200e3354aed94bbbfec7e6bbb7e4d9d78aa9b28` |
| `what-helps.pdf` | 37 | 544,313 | `684d6dff07fede74de8591b93cdfbc07d9bcc1c3dfa10982cc6ce8f531c9b7f1` |
| `when-does-a-smaller-mistake-last-longer.pdf` | 8 | 298,881 | `c92c37705bcaae75bbd31e7c284d7c1af3a6ec107f6390e37db79bb8bf96c136` |
| `who-wins.pdf` | 48 | 644,765 | `dbba0d5854a57bbcd1e6a49de83a89a24eff233b28a8574c47351fcfc8b1fccf` |
| `harmless-apart.pdf` | 10 | 336,144 | `900dbf48d52053ef23963779fc4811356a94926656e583ba4a73d2f55950767d` |
| `are-the-losers-the-same-people.pdf` | 10 | 314,703 | `bbfddb6f7a4a2b5d7c5ae17ed4d25b821f3a524255f7c762b31125847837d860` |
| `when-the-terms-change.pdf` | 75 | 827,687 | `8f2810fff67aaacb8afa3437b5e9a305ff2aaf752173e6cab2b6c93951e61077` |
| `two-accounts.pdf` | 12 | 344,762 | `42885bef1b71f6fc56ec355266948ec26a20559946cd08159b937e1eb89b1b47` |
| `best-pay.pdf` | 21 | 451,328 | `830918c2baf9ed6d08d54be3f7107ac527a15bfda486d7acd39c9852dc14976c` |
| `never-seen.pdf` | 15 | 404,661 | `fdce2001ec256571c257e66af74594a17fa7f254cbfefd41b5fd9a64a2e1225b` |
| `how-high-can-a-wrong-price-go.pdf` | 8 | 287,541 | `f96710aae616fa4a918fa13df1ef3d842f732e580782b00df5aec8023a6a51a3` |
| `how-long-can-a-mistake-last.pdf` | 59 | 694,352 | `0c336d02f63dba93d2cddaa3492e04da4106912aa6fc7aefedc4d873ba0342b5` |
| `what-ends-a-mistake-that-feeds-itself.pdf` | 9 | 302,271 | `8e099531711a85b99fafd99c5a154668fd33348f59bdbe537d9c0767b057d5f7` |
| `results-kept-from-the-workshop.pdf` | 78 | 879,761 | `232b76d8dba76fa757e16155f57263099c244676f21f60caf8884be8e19f2247` |
| `the-record.pdf` | 63 | 581,647 | `5679d6cce1673dc0370cb6d813eb0fd6ed8cac2657caba72258cc67bc5847619` |
| `pay-for-risk-or-a-mistake.pdf` | 41 | 449,268 | `55cff4e5eff1dcff555cfe9e0f54740eae06e4279d047c6f1d15b5d7ced25fae` |
| `how-investors-err.pdf` | 25 | 373,171 | `ac4aaccdcaf374008f5468ac79e9323c82dd5ee54e39d7ede813b3502dec1b7c` |
| `how-a-story-moves-a-price.pdf` | 19 | 301,046 | `d29537e26b43d5cf5e56411f38423d9987a0807af9444fba4a2089ad2b48faa4` |
| `what-trading-does-to-a-price.pdf` | 24 | 377,377 | `90231ed880a01274b3a96cf6c2038fa9a82e1b570266566abf4034483372386e` |
| `the-same-thing-at-two-prices.pdf` | 24 | 348,058 | `641144b6b15385cddf35a4f15f8cc5e29c7ad210870e11d7c8d8c752a2424995` |
| `least-wait.pdf` | 7 | 301,561 | `235fd5946d7469591907ea0341823828764bad720f9d256718db6a3f7ede8698` |
| `which-wrong-prices.pdf` | 8 | 300,645 | `1c89ab2c4129142acb2389a03c4905fbe5a783519fc7902a4c82a358fd180302` |
| `absurd-prices.pdf` | 28 | 349,035 | `1c2f07123636a7dfe6fcde7cfdd4b785ff6d5ec0ccdd3a7e18f41a495c4ca41f` |
| `which-shapes.pdf` | 12 | 315,155 | `50684ba019c6e2954ab009a5ad483f7be662a6f760d08dd2cc1ef07ff5f5590a` |
| `prices-that-move-without-a-reason.pdf` | 27 | 382,292 | `c3fa07162d81e704a8b4c0d16377bb3c565f6f95bbfa3ff1874be116cf155a89` |
| `when-nobody-knows.pdf` | 50 | 617,656 | `039a541da5c89c173d6c54262a7535f156a0eb490548280fd79580d730332960` |
| `whose-money-corrects-a-price.pdf` | 30 | 353,023 | `37028ef6d760f517add05804fe446cfba6540eed157c639a562f8f1e2f545859` |
| `markets-side-by-side.pdf` | 45 | 520,275 | `19893672a7c7de74955b849276a77f1e53b05e596318978d042f1d416614de29` |
| `what-do-loans-add.pdf` | 12 | 332,836 | `809ae6836a43b3d5a8666c7f496d022aafb58e0b5027b72fc9cd14ee219356c1` |
| `fast-moves-without-news.pdf` | 27 | 402,745 | `709efdf4e3bdeaca616f1b82f91006cbe1b0c2a67ef7a2080bf95e747727bec3` |
| `winners-and-losers.pdf` | 22 | 407,139 | `ddae52cfc80b546638a16d70876f174d62e945661240085ffe525a0f27f41399` |
| `learning.pdf` | 27 | 412,175 | `cc66e02c06ea2b5111971c5f60aacd030a72e84b918627ce2f3513bdc119eb24` |
| `different-markets.pdf` | 22 | 456,402 | `24f8b9459efd49d2064adb71f526add50bf20cfba8e1e8894c64976fcc8f6fb9` |
| `shares.pdf` | 6 | 278,781 | `bddabdec19a4b3039bf804d034779143b4b41f53a0bf03d9fea157520b37e2ea` |
| `houses.pdf` | 8 | 290,817 | `d350e7e622f54e0414b3cd28e0579407a44e0031a297368860c3c1133c70ab7f` |
| `government-and-corporate-bonds.pdf` | 9 | 300,921 | `f2a53cda27db0f575f7de03f9376c8b22c3f72a4036d45d8eb6dbb0863987210` |
| `private-firms.pdf` | 4 | 262,349 | `2c131aa99383ffdd4a4e6f4ddce0541319bf81b6ab82f01ccd2340493f901b6f` |
| `currencies.pdf` | 10 | 300,693 | `214edbde0e32326ae467411bdddc18e5520fd2bb5b87d69a9e2f433959d166a6` |
| `crypto-assets.pdf` | 9 | 318,178 | `38274678a7b6fd5f4fdd5f6017e27b72adc8ce14b3c1b16fc7853c9baa74bf25` |
| `commodities.pdf` | 9 | 308,422 | `41f3340fdffc34276ec856d1d0ef4feeeaecd226937b819c7b9054db6db33c7e` |
| `options.pdf` | 9 | 301,598 | `64a3f9e7058e4a077a0d5689471a4793247706380d50bed3d7097675a11e0718` |
| `betting-and-prediction-markets.pdf` | 9 | 294,906 | `47b770248fad26f31ff3eb23bd433461dbc9f8752208f80904994722a6f69ae2` |
| `remedies.pdf` | 38 | 502,271 | `115c414447c9c9a1a2e7fc69000dc360cb7ae0f480783d5dcfce6a33af1157a0` |
| `open-questions.pdf` | 30 | 455,998 | `7aa8761be9ae7fc323ff009afdc166cf644eef563d167614104ee418f57c8af4` |
| `do-markets-learn.pdf` | 19 | 350,893 | `836614cca681f54d764bbb81388c1d5457b11d9468de962eb69ad3e6ec5817d9` |
| `what-teaches-a-crowd.pdf` | 11 | 328,461 | `d3e903019b6b6b6ddb092a849c85ac1085df1b96da779e6405938612dc2f8c15` |
| `why-do-holders-not-see-what-a-wrong-price-costs-them.pdf` | 19 | 416,173 | `d20b57854c9212f9b7dccf5d7e41c7ea6477034df1fa94960e131792baf30d7e` |
| `what-is-a-coin-worth.pdf` | 17 | 341,406 | `f2165010b84ed230be99eaeeabd21623393fb2c495575ee1eb6252e754b3060a` |
| `what-is-a-barrel-worth.pdf` | 18 | 275,129 | `077fa06c39213807b3d663cccb2b27c3c25212a5bca6be90b7abc4dc83e8897e` |
| `can-an-option-be-too-dear.pdf` | 14 | 350,113 | `94194ae2419694fecf20a6f7e692e0c1a0127127fd5775799caa79e9d8315307` |
| `do-bettors-get-the-odds-right.pdf` | 14 | 286,635 | `6249278d71b6ce1aa44ee0dad7c04cd85885b61e2e99fe2c6a7fb7bfeed84dff` |
| `why-do-exchange-rates-move.pdf` | 15 | 337,103 | `15e712d4bf0443d50cc71cc5034ef0fbd0ed7640631d023517137315cd4a17d4` |
| `the-theory-as-one-book.pdf` | 1318 | 7,898,887 | `0f21c2798a24c93b626445efe0bd34b5c6f30ec231841c2e8e64f434653e71ad` |
| `the-core-text.pdf` | 91 | 888,237 | `bef7fe4d2412fb043876be846913c3bbfa3f2b4edb2710e9d6926f9ed3c56ff5` |
| `the-new-results.pdf` | 222 | 1,756,732 | `e4b094a75c89e04fa714c09b4c0a2c69b9e0525b773c04d360b6f704a733806f` |
| `lipnowski-ravid.pdf` | 3 | 232,900 | `5594489a462710d205f600fe999f170b874ec3ff1970dbbead0ce1999097c280` |
| `kamenica-lin.pdf` | 3 | 248,264 | `e4c51fcc6805b054abe6df92b3f88490db10d50b069c6ca003ada8ea889b164e` |
| `the-theory-part-1-the-four-laws.pdf` | 220 | 1,754,495 | `6f5e6793245ced474bac3d5c4d5e062964bd2e4ccd9c6eab04edcf9c2a7b88cd` |
| `the-theory-part-2-strategic-trade.pdf` | 258 | 2,042,480 | `b1eb236c8d6bc09772c2ba103a390cdb203fe8052b06b39fc05ffc0c487b0657` |
| `the-theory-part-3-a-market-that-pays-all-its-bills.pdf` | 125 | 1,235,431 | `4f9bf5b2860e5e59c8e9ae93d875416522634e9dca2ac694e84bb535f7f52462` |
| `the-theory-part-4-contracts-for-trading-capacity.pdf` | 167 | 1,473,641 | `4305726e64f8ea4fcf098a2b063957831b6321741d218485057930e0a7cd5b7a` |
| `the-theory-part-5-the-cost-of-trading.pdf` | 259 | 1,960,752 | `90d989527b20576fe8796b8723dfd587691a0bbae982b251fe60e8e88cbd010b` |
| `the-theory-part-6-news-that-jumps.pdf` | 77 | 857,142 | `21f66159b61acc158d930780fc97ce154121f4156391fbc0cb0a9efe24a8c408` |
| `the-theory-part-7-the-watched-agent.pdf` | 31 | 552,404 | `7630538be0f08cf28fa859afe1946dd8ad04e49bb96d11f0325e145286630101` |
| `the-theory-part-8-audits-and-penalties.pdf` | 125 | 1,240,086 | `31e847de1ef00a81a0c1aee9633c0e9da39925070ebc240372136fb672e0fa56` |
| `the-theory-part-9-measurement.pdf` | 56 | 733,748 | `10b50f930b1818c2a94790972b73861b3936f6e2dfbe254017f97958d2d14d60` |

Registers: `releases/claims/`.
The version DOI of v53.28 is `10.5281/zenodo.25647786`; Zenodo assigns that of v53.29 after the release. The concept DOI
`10.5281/zenodo.25565264` resolves to the latest archived edition.
