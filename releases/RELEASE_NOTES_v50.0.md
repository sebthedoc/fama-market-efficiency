# The Price of Being Right, edition v50.0 (25 December 2026)

Edition v50.0 puts the repository in a new order. It has no new results, and the words of the older texts are those of v49.1, apart from title pages and from addresses of files that two texts print.

## The new order, and why

Until now the folders showed how the work had grown: a text to start with, eight companion works, a shelf of reviews, a book in nine parts, two more volumes. The same subject stood in several places, and a reader could not tell where to begin. Now the repository is arranged by the question it asks.

- `monograph/` is for readers. Its fourteen chapters follow the life of a wrong price: what a right price would be, what keeps prices right, how they go wrong, why they are not corrected, how large the error gets, how long it lasts, who pays, and what helps. The page of each chapter says what is known from others, what we add, what is open, and how good the texts behind it are today.
- `proofs/` has the full proofs: the book in nine parts, the core text, the new results, the appendices, and the parts checked by Lean.
- `verification/` stays where it was: the record of checks, and the programs behind the computed steps.
- `findings/` has results that came up on the way. Most do not answer the question; chapters point to the parts that do.
- `releases/` has a note for each edition, the change log, the registers of claims and the evaluations of old editions.

Two chapters are written as one text each: *Introduction* (Chapter 1, 19 pages: the aim, why the question matters, and the answers in short) and *What keeps prices right* (Chapter 4, 26 pages). Each has been read once by another AI than its writer, and by no human referee. The other twelve chapters are not written yet: the page of each is a list of what to read, section by section, in the older texts. Those texts stand unchanged under the chapters.

New pages: `monograph/README.md` (the contents), a page for each chapter and market, `monograph/QUESTIONS.md` (from 33 questions to a short answer and the place to read), `STRUCTURE.md` (how the repository is arranged) and `CONTRIBUTING.md` (how to take part). The front page is shorter; its opening text is the same.

## What moved

| Until v49.1 | Since v50.0 |
|---|---|
| `how-wrong/`: the text to start with and seven of its companion works, the record | under the chapters of `monograph/`, each in the folder `background/` of its chapter |
| `how-wrong/`: the appendices; its small Lean project | `proofs/from-the-works/`; `proofs/lean-from-the-works/` |
| `how-wrong/`: *Results kept from the workshop* | `findings/from-the-works/` |
| `what-others-have-found/`: fifteen reviews | under the chapters of `monograph/`, in `background/` |
| `monograph/`: the book, its parts, the core text, the new results | `proofs/` |
| `lean/`, `LEAN_PROSE_BRIDGE.md` | `proofs/` |
| `release-notes/`, `reviews/`, `CHANGELOG.md`, registers of claims | `releases/` |

1,020 files have a new place. The names of the PDFs are the same as before. `releases/README.md` has the old and the new place of every text, and `releases/OLD_ADDRESSES.md` of every old folder.

## Which links break

- A link to a file or folder of the main branch under an old address leads nowhere now. This holds for links to single PDFs in `how-wrong/`, `what-others-have-found/` and `monograph/`, and for links to `lean/`, `reviews/`, `release-notes/`, `CHANGELOG.md`, `LEAN_PROSE_BRIDGE.md` and the registers of claims.
- Links to a release, to a DOI and to the pages of the web site still work. The archived editions keep their files under the old addresses.
- On the web site, the address that the book had until v48.0 now shows a page that leads to the present file, and an address that does not exist shows a page that leads on.
- The book prints addresses that begin with `lean/`. They now begin with `proofs/lean/`. The same holds for the registers of claims and for `proofs/LEAN_PROSE_BRIDGE.md`.
- Records of the ledger keep the addresses of their time. A table leads from them to the present files, so no text has to be checked again only because it moved.

## Files

New: `monograph/introduction/introduction.pdf` and `monograph/what-keeps-right/what-keeps-prices-right.pdf`. In *How wrong can a price be?* and *When the terms change* the printed addresses of files changed and nothing else. The other files have the same text as in v49.1, apart from title pages.

The place to start is still *How wrong can a price be?* (72 pages, with 43 pages of appendices); the *Introduction* (19 pages) is a shorter way in. The way through all texts, chapter by chapter, is `monograph/README.md`.
arXiv ([arXiv:2612.40434](https://arxiv.org/abs/2612.40434)) holds the earlier edition v40.1; later editions are on GitHub and Zenodo.

| Asset | Pages | Bytes | SHA-256 |
|---|---:|---:|---|
| `how-wrong-can-a-price-be.pdf` | 72 | 728,733 | `fce74778214287a930e2b5c656b4c1dc5dbe2b62b49414c2ec9cd6fc3ab41b01` |
| `how-wrong-can-a-price-be-appendices.pdf` | 43 | 613,763 | `0a8f79c887a42206788962d2e65a8b508524af6fd256e300b6c75a1c1be95ec7` |
| `introduction.pdf` | 19 | 374,984 | `b3d53ec729b9b65a3154a6333db6da9ce00c9393fde21f82c2aecb600443d9c2` |
| `what-keeps-prices-right.pdf` | 26 | 463,207 | `80c859b765e4d2b63f1983afa89aea67fd42929242a8d2ac6e76ecf4efc1a6ab` |
| `a-billion-investors.pdf` | 89 | 925,059 | `149a5b6559c94104bf8838284389be52501a9a0f221315a01a35932128261487` |
| `hard-to-beat-and-still-wrong.pdf` | 57 | 712,555 | `436ce2bfc569f324445cdb1391dfa1226c85475aaa92a66346db62c78a56ac95` |
| `when-correction-stops.pdf` | 84 | 901,959 | `fcd0d0e6940db0be48f551b4e3b6d89a869b7e596814abbc260fd85d0d1ca422` |
| `what-helps.pdf` | 37 | 543,367 | `2c51d016b0142ee17c20cd60af9cd21c163c6ecb0e9fdcb862c610d15b54d82a` |
| `who-wins.pdf` | 47 | 639,012 | `0f06936f20e5ceaa593c8560c9f51d4ec50542e378317b0dde5b778bea2fa881` |
| `when-the-terms-change.pdf` | 75 | 827,199 | `970861dc2accbac8d162cd27b9815b4b88f3951f5082607ccce872e4505f1f7c` |
| `how-long-can-a-mistake-last.pdf` | 59 | 693,808 | `025851911901f1fb47e7b1e4c773abcb5d3074410af3506879fe7c6174a38136` |
| `results-kept-from-the-workshop.pdf` | 78 | 878,453 | `8ee66cdf10d2470b0deb9937275930fca7311283732541673356fb7be034f613` |
| `the-record.pdf` | 63 | 577,581 | `51cd8cc23f4412e079d79a39568228fe2e43bc246bd0c77c695fe6cd3858a2e1` |
| `pay-for-risk-or-a-mistake.pdf` | 41 | 449,158 | `5aeac02ef5d521c229cbd479eb5332e9f9d59d19d389ba1cecee7dc36e5c6046` |
| `how-investors-err.pdf` | 25 | 373,366 | `75ba920771a1e3aef00786f0b51bf59d3c63d86d6d11c089aebf85850836c439` |
| `how-a-story-moves-a-price.pdf` | 19 | 300,665 | `fbacbc06414fcb9036b809741e38e284e1198ce6f26bd18d376f93ffa74f5701` |
| `what-trading-does-to-a-price.pdf` | 24 | 376,947 | `7f43379b530c697d1fb3e77c3fa3292a826bdb6503c9e5ba0e9ffcd531e0facb` |
| `the-same-thing-at-two-prices.pdf` | 24 | 347,904 | `ee243b0984bf80c2ec552bfb495938b5bf0ab660fe2995e522a8d0ebad068536` |
| `absurd-prices.pdf` | 28 | 348,357 | `675d6ff0fe40f83b51b7b302063ce7b2c5f3eea47f1182c990aa56371ccfe20c` |
| `prices-that-move-without-a-reason.pdf` | 27 | 381,420 | `fb4666b8cd1190fe7da26606361810aee5c1ec08cbe5f8c60510530e9ea58c1d` |
| `whose-money-corrects-a-price.pdf` | 30 | 352,752 | `a71870462edff92fc3cc8bd5dece3a3d18ecb9732ec313475f8ad966a4f49c0d` |
| `markets-side-by-side.pdf` | 45 | 519,560 | `a1ba6504acc73eded2a11cc71a03d31346b57e5654e0c02b05c5f2a238186b04` |
| `do-markets-learn.pdf` | 19 | 349,671 | `a46567c9a9e25ead250c83b884d4e2cf819d39670c7917a755790f121790865a` |
| `what-is-a-coin-worth.pdf` | 17 | 341,130 | `f9ffa325edf4386046d6d7facba599984d61ff87f73a337785431caf033ff577` |
| `what-is-a-barrel-worth.pdf` | 18 | 274,875 | `4809142c30b22fc9ed2538c36780dc184e763f91351437069d46223ef1a5c08e` |
| `can-an-option-be-too-dear.pdf` | 14 | 349,722 | `5a80869673818ab9cedd7e09d9758e2e9b4c05e5c100e547a3dc0f54ab5cce14` |
| `do-bettors-get-the-odds-right.pdf` | 14 | 286,260 | `897f14a9bcfe84e058fa326f2953e643a607c0327f12a67fc304ceaead48f699` |
| `why-do-exchange-rates-move.pdf` | 15 | 336,855 | `c666d0d30959be16ad6e768d34f0e404c932ddc904e69e9195642ea7f839b8df` |
| `the-theory-as-one-book.pdf` | 1317 | 7,896,108 | `60df7f46115aee5c06e348c0bfa1d2a48b1d64c3480562b90354e2075f896c9b` |
| `the-core-text.pdf` | 91 | 887,852 | `ceb267ef13677af12f624d89bfe4bca8f64c61a5e7da951becf4d6c12756662b` |
| `the-new-results.pdf` | 222 | 1,756,592 | `861e0e23617389e24192fe7d1c9540974eedad98b504c5f28a933962fe04fced` |
| `the-theory-part-1-the-four-laws.pdf` | 220 | 1,754,295 | `f2b6e443810f1731e46eeb475ea0a471b6c54e5da602e9d95976d2199a221f8b` |
| `the-theory-part-2-strategic-trade.pdf` | 258 | 2,042,616 | `a88b3f77e9b80e6bb2e75d05de722c9da1eba5289e4443648a1d9e35f541c738` |
| `the-theory-part-3-a-market-that-pays-all-its-bills.pdf` | 125 | 1,235,431 | `4f9bf5b2860e5e59c8e9ae93d875416522634e9dca2ac694e84bb535f7f52462` |
| `the-theory-part-4-contracts-for-trading-capacity.pdf` | 166 | 1,470,764 | `ffd8eee1ee5b54e6c2038af8414aac6d26fb07e2e75e107650be2c1fbf224ef5` |
| `the-theory-part-5-the-cost-of-trading.pdf` | 259 | 1,960,542 | `2bea2c0d15ddd19570415904b086a1e90f55971b55a1e9299bd79188a4397215` |
| `the-theory-part-6-news-that-jumps.pdf` | 77 | 857,126 | `e356c46868ebf3a986c07e6d71600e5f5f3fc2fca505bb97057c185a0a9df4a5` |
| `the-theory-part-7-the-watched-agent.pdf` | 31 | 552,404 | `7630538be0f08cf28fa859afe1946dd8ad04e49bb96d11f0325e145286630101` |
| `the-theory-part-8-audits-and-penalties.pdf` | 125 | 1,240,006 | `af4ba35985a240c3732210c1b74ef788bd74f4ceb2bc8174cb01bb381d42dd87` |
| `the-theory-part-9-measurement.pdf` | 56 | 733,748 | `10b50f930b1818c2a94790972b73861b3936f6e2dfbe254017f97958d2d14d60` |

Registers: `releases/claims/`.
The version DOI of v49.1 is `10.5281/zenodo.25630761`; Zenodo assigns that of v50.0 after the release. The concept DOI
`10.5281/zenodo.25565264` resolves to the latest archived edition.
