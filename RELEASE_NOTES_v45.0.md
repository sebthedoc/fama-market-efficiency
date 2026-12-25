# The Price of Being Right, edition v45.0 (25 December 2026)

Edition v45.0 adds three reviews to the shelf *What others have found*, which now holds ten, 229 pages in all. The first page of the shelf leads from 28 questions to the review and the section that answer them; eight of the questions are new.
The reviews hold no new results of ours. The main sources of each review, two to eight of them, were read from first page to last, mostly without their online appendices. The other works were read at the passages that carry the claims, and some only in an abstract or a summary. Many works, main ones too, were read in a draft. Every figure was looked up at its place in the source, except a few that we know only from a summary or from an earlier check. AI wrote the reviews and other AI readers checked them. No human referee has examined them.

New, in the folder `what-others-have-found/`:

- *Whose money corrects a price?* (23 pages): Who can act on a wrong price, and what stops them?
- *Markets side by side* (24 pages): How do ten kinds of markets differ in their errors?
- *Do markets learn?* (19 pages): Who leaves, who learns, and do prices get better?

False as printed, now corrected. No theorem rests on either:

- Book, Numerical result 5.156 (i). The table belongs to a mean state that starts from minus the cosine that was printed. With the start as printed, five of its six columns have the wrong sign. The figures in the table stay; the text now names the start that was computed.
- Book, Numerical result 5.154. The same sign was missing in the sentence on the coefficient for r = 1.

Also corrected:

- Book, Numerical result 5.156 (ii). Three errors (0.083, 0.063 and 0.046) belonged to another scheme than the one of the table. For the scheme of the table they are 0.108, 0.075 and 0.052. Numerical result 5.154 now says what a reader needs to rebuild the scheme.
- Book, three sentences on the change of sign of the net effect said that no analytic mechanism is known, and a fourth that its dependence on k was not computed. The book itself has an exact criterion (Proposition 4.122) and the dependence on k (Proposition 4.121). The sentences now point there.
- Book, Lemma 8.96: one step of the proof used a bound that depends on more than the constants named in the lemma. The lemma is right, and the step now uses the right bound.
- *How wrong can a price be?*, Chapter 4: among the shares that were dearest to borrow the highest fee was 79 per cent a year. The text gave 55, which is an example in the source and not the highest.
- Comments in four Lean files: a power of ten, a rounded bound, a lemma that is not there and a corollary that exists for scalars only. No Lean statement or proof has changed.
- Credits in the book to Budish, Cramton and Shim (2015), Paul (1993), Duncan (1970) and Kadota, Zakai and Ziv (1971), of which Paul and Kadota, Zakai and Ziv were read as abstracts only, and a few small wordings.

What has been read and when, and, where it was recorded, by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger).

Files. The names keep the version in which a file first appeared, so that addresses do not break; the title pages of the works, the core
text and the new results say in which editions a text was corrected; those of the book and its parts do not. New: `whose-money-corrects-a-price-v45.0.pdf`, `markets-side-by-side-v45.0.pdf`, `do-markets-learn-v45.0.pdf`. Rebuilt with corrections: `how-wrong-can-a-price-be-v42.0.pdf`, `a-billion-investors-v42.0.pdf`, `the-price-of-being-right-v41.0.pdf`, `the-price-of-being-right-v41.0-part1.pdf`, `the-price-of-being-right-v41.0-part2.pdf`, `the-price-of-being-right-v41.0-part3.pdf`, `the-price-of-being-right-v41.0-part4.pdf`, `the-price-of-being-right-v41.0-part5.pdf`, `the-price-of-being-right-v41.0-part6.pdf`, `the-price-of-being-right-v41.0-part7.pdf`, `the-price-of-being-right-v41.0-part8.pdf`, `the-price-of-being-right-v41.0-part9.pdf`.

The same files as in v44.0: `how-wrong-can-a-price-be-v42.0-appendices.pdf`, `hard-to-beat-and-still-wrong-v42.0.pdf`, `when-correction-stops-v42.0.pdf`, `what-helps-v42.0.pdf`, `who-wins-v42.0.pdf`, `when-the-terms-change-v42.0.pdf`, `how-long-can-a-mistake-last-v43.0.pdf`, `results-kept-from-the-workshop-v43.0.pdf`, `the-record-v42.0.pdf`, `pay-for-risk-or-a-mistake-v44.0.pdf`, `how-investors-err-v44.0.pdf`, `how-a-story-moves-a-price-v44.0.pdf`, `what-trading-does-to-a-price-v44.0.pdf`, `the-same-thing-at-two-prices-v44.0.pdf`, `absurd-prices-v44.0.pdf`, `prices-that-move-without-a-reason-v44.0.pdf`, `the-price-of-being-right-v41.2-core-text.pdf`, `the-price-of-being-right-v41.2-new-results.pdf`.

The place to start is still *How wrong can a price be?* (72 pages, with 43 pages of appendices).
arXiv ([arXiv:2612.40434](https://arxiv.org/abs/2612.40434)) holds the earlier edition v40.1; later editions are on GitHub and Zenodo.

| Asset | Pages | Bytes | SHA-256 |
|---|---:|---:|---|
| `how-wrong-can-a-price-be-v42.0.pdf` | 72 | 727,440 | `3ffaecb39dd47ac91f9e1c73f39f66d4a56b727bf524d48d479e9aebae972d33` |
| `how-wrong-can-a-price-be-v42.0-appendices.pdf` | 43 | 613,534 | `81e7c3c9442c9dcdd1f937299bbb7745e3497c56a7ecd6bb10773851a472caeb` |
| `a-billion-investors-v42.0.pdf` | 89 | 924,704 | `b3eaa30b3ad722bb9d1ac41a7e95c71e10ee8e8e1e1510ca5ccf9113b3d3abe5` |
| `hard-to-beat-and-still-wrong-v42.0.pdf` | 57 | 712,105 | `f1e659b3920a2dbf2dabbcb0fb645979a40d414394ca0ca66e026548aad781ba` |
| `when-correction-stops-v42.0.pdf` | 84 | 902,090 | `c72463c86956943a27dc5af33d9a5e04adc5cc5b370df5d2e6cfe310e2c39b96` |
| `what-helps-v42.0.pdf` | 37 | 542,986 | `160cf1693dd5844b07080f58fc8b0d7f338686651fc50d6691832a7f60651239` |
| `who-wins-v42.0.pdf` | 47 | 638,475 | `11d7495603b83146815e57f5e0858fc28a2d694cd7f37c7096684a07c646af38` |
| `when-the-terms-change-v42.0.pdf` | 75 | 827,029 | `1dcc1e50c79095a92cb72eb0fef10a168f0a14f276849ab74b3a2eea9b427a51` |
| `how-long-can-a-mistake-last-v43.0.pdf` | 59 | 693,397 | `d1558438a71bb16e416462b4c07d970fc0d346cc6d2cd881cb6ad2b83cd87694` |
| `results-kept-from-the-workshop-v43.0.pdf` | 78 | 878,435 | `8f6c9dcbab0888189c1acdb7f1eb771838d488c733a0fa486d502bd62f91113b` |
| `the-record-v42.0.pdf` | 63 | 577,333 | `d1051c6bfc10e156f876ba67c842b82b70eb9fdb04340a9383b49b566ffad564` |
| `pay-for-risk-or-a-mistake-v44.0.pdf` | 23 | 299,983 | `f6fd14f962694f3f3353078691eeaa77cc8565f5d79586b489f3b76294e241c6` |
| `how-investors-err-v44.0.pdf` | 23 | 359,050 | `d1c123f714a7cf45b41e79bed5156f135144530899578587615d390eb797c082` |
| `how-a-story-moves-a-price-v44.0.pdf` | 19 | 300,260 | `973f807cfc2b9f9579b8169fc47dae9fc24d93d90d080a716791016bfe144030` |
| `what-trading-does-to-a-price-v44.0.pdf` | 24 | 376,307 | `71ccab0e9dce14952ee0a3219f8c62786c0a7ac806f6ba73c4f2fb4710a84a88` |
| `the-same-thing-at-two-prices-v44.0.pdf` | 24 | 346,797 | `de0e16ec9ee958ff61bfcf2abda51963c36716c8eb8c84bcb8bcfa22b42acf78` |
| `absurd-prices-v44.0.pdf` | 24 | 329,257 | `3308238b888cb118d6948eea5e06b7a1581436ad0b2e00e2223827b75ffd988d` |
| `prices-that-move-without-a-reason-v44.0.pdf` | 26 | 379,273 | `2e98b4904cec5df733b49b163628e9407cba0f61218c66952fb53b45a8faf9cf` |
| `whose-money-corrects-a-price-v45.0.pdf` | 23 | 323,699 | `6bc4701e88e9688d8c889da92e20f0c42eb651ab7b8936ed8f50b5a3d0577040` |
| `markets-side-by-side-v45.0.pdf` | 24 | 380,504 | `d1b4b680321f6a47c30c7804d6bb1b4383c696575f1fb2bf7900d9d7186821f0` |
| `do-markets-learn-v45.0.pdf` | 19 | 348,311 | `421e7c7e201ece6dda2d5b8b6559bfc847752168054518e58105d5b5a87cf1bc` |
| `the-price-of-being-right-v41.0.pdf` | 1317 | 7,896,000 | `4502cc1c69bfbe0aa48ea0358599bc2021660aa9fa52d392f3c8e0a9af800e17` |
| `the-price-of-being-right-v41.2-core-text.pdf` | 91 | 886,277 | `4ca5d303886315a42cd2f85053880c3d6a531cecaa55ea7a8d348fe6ec6baea2` |
| `the-price-of-being-right-v41.2-new-results.pdf` | 222 | 1,755,719 | `bfda5e3c1b26f11c67d378509287e726abe398ee95fab4c865264f21df8fd136` |
| `the-price-of-being-right-v41.0-part1.pdf` | 220 | 1,754,295 | `f2b6e443810f1731e46eeb475ea0a471b6c54e5da602e9d95976d2199a221f8b` |
| `the-price-of-being-right-v41.0-part2.pdf` | 258 | 2,042,616 | `a88b3f77e9b80e6bb2e75d05de722c9da1eba5289e4443648a1d9e35f541c738` |
| `the-price-of-being-right-v41.0-part3.pdf` | 125 | 1,235,431 | `4f9bf5b2860e5e59c8e9ae93d875416522634e9dca2ac694e84bb535f7f52462` |
| `the-price-of-being-right-v41.0-part4.pdf` | 166 | 1,470,764 | `ffd8eee1ee5b54e6c2038af8414aac6d26fb07e2e75e107650be2c1fbf224ef5` |
| `the-price-of-being-right-v41.0-part5.pdf` | 259 | 1,960,542 | `2bea2c0d15ddd19570415904b086a1e90f55971b55a1e9299bd79188a4397215` |
| `the-price-of-being-right-v41.0-part6.pdf` | 77 | 857,126 | `e356c46868ebf3a986c07e6d71600e5f5f3fc2fca505bb97057c185a0a9df4a5` |
| `the-price-of-being-right-v41.0-part7.pdf` | 31 | 552,404 | `7630538be0f08cf28fa859afe1946dd8ad04e49bb96d11f0325e145286630101` |
| `the-price-of-being-right-v41.0-part8.pdf` | 125 | 1,239,908 | `a11d396f5437b90cf33581ae6dba5cce409a14573adedf559f1c69db107e3b85` |
| `the-price-of-being-right-v41.0-part9.pdf` | 56 | 733,748 | `10b50f930b1818c2a94790972b73861b3936f6e2dfbe254017f97958d2d14d60` |

Registers: `how-wrong/claims.json` (278 entries).
The version DOI of v44.0 is `10.5281/zenodo.25627623`, that of v45.0 is `10.5281/zenodo.25628110`. The concept DOI
`10.5281/zenodo.25565264` resolves to the latest archived edition.
