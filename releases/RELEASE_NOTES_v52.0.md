# The Price of Being Right, edition v52.0 (25 December 2026)

Edition v52.0 is the first in which all fourteen chapters of the monograph are written as one text each: Chapters 12 and 14 are new, and Chapters 1, 2, 3, 5, 6, 7, 8, 10 and 11 have new versions. It has no new theorems.

- New version: Chapter 1, *Introduction* (23 pages). In Section 1.5.2 an error of fact is corrected: in five of six series of surveys, and not in all six, people expected higher returns after prices had risen (Greenwood and Shleifer, 2014). It names two more works by others that come near ours (Gârleanu and Pedersen, 2018, and De Grauwe and Grimaldi, 2004), gives more of the field's own terms, and says more fully what we add. The definition of a right price is the same.
- New version: Chapter 2, *The right price* (25 pages). One pointer has changed: how much of the fall of published rules was luck is told in Chapter 11. One condition is put exactly: a price above the most that a thing can ever pay is an error as long as a sure unit of money later is worth no more than one today. Earlier editions said it less exactly.
- New version: Chapter 3, *Seeing a wrong price* (23 pages). It now tells the case of a British government bond that was certain to do worse than a portfolio of other bonds while the returns of the two did not show it, and points to Chapter 12. It also says that what we found on the cost of correcting does not speak for our laws. A credit is corrected: a rule in Section 3.6.4 that was marked as ours had been printed by Kyle and Obizhaeva (draft of 2019).
- New version: Chapter 5, *How prices go wrong* (24 pages). The first page now says what the chapter adds: an order among the ways in which a price goes wrong, which is no finding, and a sum in a simple model. A model by others, in which traders go over to the rule that has paid better, is told. A false sentence is corrected in Section 5.4: earlier editions said that laboratory markets in which people follow the price strongly did not settle. The source shows this for its computer runs only (Anufriev and Hommes, version of 2009).
- New version: Chapter 6, *Why correction fails* (32 pages). The first page now says what the chapter adds and under which conditions. New are an American experiment on short selling, the exception that Milton Friedman himself named, and a model by others in which correction of a visible error stops. That correctors leave is no longer called open without its conditions. A condition is added in Section 6.3.2: that there is a highest bill for every stay that ends holds if no news arrives.
- New version: Chapter 7, *The size of the error* (32 pages). Its account of how an error answers to the cost of correcting it is new. By a rule that we had fixed beforehand, the only published figure we could read that touches hidden errors counts against us. The check of the curves in Figure 7.1 for larger jumps is now told, and it agrees only roughly.
- New version: Chapter 8, *How long errors last* (29 pages). The first page now says what the chapter adds, and that one prediction failed. How much of some well known gaps was an error is now called unknown where it is.
- New version: Chapter 10, *Winners and losers* (13 pages). Only a pointer has changed.
- New version: Chapter 11, *Learning* (19 pages). Two findings from laboratory markets are told more exactly. Where newcomers keep arriving, bubbles still became smaller, but more slowly (Xie and Zhang, 2016); earlier editions said, from a draft, that they were not significantly smaller. And what people learn in one market did not protect them in a harder one, though it seems to be the conditions more than the change that made the bubble high (Hussam and others, 2008).
- New text: Chapter 12, *Remedies* (22 pages). Which rules, contracts and penalties make prices less wrong, and how right should a price be? It orders the remedies that have been tried or proposed by what each does for the one who corrects a price. What we add is proved in models of hidden errors only and has not been tried on a market; we recommend no remedy.
- New text: Chapter 14, *Open questions* (21 pages). Seven questions that nobody has answered as far as we know, or that are open for us, with what an answer would need; four attempts to test our own theory; and ideas of ours that failed. It has no new result.
- An error of ours in editions v51.0 to v51.2: a paragraph at the head of Section 5.4 was missing from the PDF of Chapter 5. In the source it stood behind a comment sign. It is printed now, and a program looks for such places before each edition.
- One of our own predictions has fared worse than we said. Before looking up any figure we wrote down that the typical error grows with the cost of correcting it, with a power between 0 and 1. In the only published figure we could read that touches hidden errors, the American experiment with larger price steps from 2016, the power is -0.23, with a standard error of 0.11. By our own rule this counts against us. Earlier editions called the prediction neither confirmed nor refuted, and gave its range as 1/3 to 1, which held only for the episodes that we had chosen. It does not refute our laws, since no study gives the whole cost of correcting. Corrected in Chapters 3, 7 and 14, in *How wrong can a price be?* (Section 9), *Who wins* and *The record*.
- We said too widely that nobody knows whether the correction of a visible error can stop. Others have shown by simulation that it can, with a fixed number of traders (De Grauwe and Grimaldi, 2004). Open, as far as we know, is the case of correctors who look ahead, come and go freely and have a bill to cover. Corrected in Chapters 5, 6, 8 and 14, in *How wrong can a price be?* (Section 5), *Absurd prices* and *The record*.
- For a rule with a hard threshold at the point a = 0.15 the first computations left a sign open. A second program finds a small negative gap for the two rules that it tested. This is a numerical finding and no proof. It stands in Part 4 of the theory and in the one book, and the program is in `verification/generators/v520_threshold_015`.
- *Who wins* (Section 8) now says of the two figures on day traders in Taiwan which group each belongs to.
- *Markets side by side* told what a model of 2019, fitted to Italian shares, says of a tax on trades. It now adds that a later version, fitted to American shares, finds the opposite for most of them. Chapter 12 tells both.
- Chapter 13 now points to Chapters 12 and 14, which are there.
- The Introduction no longer says that the chapters are being written one at a time, since all are there.
- The front page of the repository, the contents and `llms.txt` now name the Introduction as the text to read first, as the site does.
- False as printed, and not yet corrected in this edition: Corollary `sx:cor:cheap` (cheap trading) in `proofs/new-results/new-results.tex` says that the share of the revenue spent on trading is larger at every finite capacity than in the limit. This holds if $a>0$. If $a=0$, which the section allows, the share is the same at every capacity. It was found by a reading on 25 December 2026, and the ledger has it as failed (V-09824). The correction comes with the next edition.
- `HOW_IT_IS_CHECKED.md` now lists the prediction on the cost of correcting among those that were written down beforehand.

## Files

Corrected: `monograph/introduction/background/how-wrong-can-a-price-be.pdf`, `monograph/who-pays/background/who-wins.pdf`, `findings/from-the-works/results-kept-from-the-workshop.pdf`, `monograph/open/background/the-record.pdf`, `monograph/going-wrong/background/absurd-prices.pdf`, `monograph/markets/background/markets-side-by-side.pdf`, `monograph/markets/different-markets.pdf`, `monograph/markets/houses/houses.pdf`, `monograph/markets/commodities/commodities.pdf`, `monograph/introduction/introduction.pdf`, `monograph/right-price/the-right-price.pdf`, `monograph/seeing-wrong/seeing-a-wrong-price.pdf`, `monograph/going-wrong/how-prices-go-wrong.pdf`, `monograph/not-corrected/why-correction-fails.pdf`, `monograph/how-large/the-size-of-the-error.pdf`, `monograph/how-long/how-long-errors-last.pdf`, `monograph/who-pays/winners-and-losers.pdf`, `monograph/learning/learning.pdf`. New: `monograph/what-helps/remedies.pdf`, `monograph/open/open-questions.pdf`. The other files have the same text as in v51.2, apart from title pages.

The place to start is the *Introduction* (23 pages). *How wrong can a price be?* (73 pages, with 43 pages of appendices) is longer. The way through all texts, chapter by chapter, is `monograph/README.md`.
arXiv ([arXiv:2612.40434](https://arxiv.org/abs/2612.40434)) holds the earlier edition v40.1; later editions are on GitHub and Zenodo.

| Asset | Pages | Bytes | SHA-256 |
|---|---:|---:|---|
| `how-wrong-can-a-price-be.pdf` | 73 | 733,920 | `2fabdf8884fb1be236a791683fc6af562bdf9a68047589f8f337f7f35d1c5cb0` |
| `how-wrong-can-a-price-be-appendices.pdf` | 43 | 613,763 | `af296805dabce372581659c82b12e43d0a6815a9f61d068373251b46cf94beb0` |
| `introduction.pdf` | 23 | 503,806 | `c72c6bc7d9c635483ba6f2b3b3d6cf72226ffbc99ed0a5ac9a8984808b8a2bd1` |
| `what-keeps-prices-right.pdf` | 32 | 499,347 | `d7c3d5a03184c4e87dbe212ef6b418a4de7d7298e8228ea098ecb5c0445657e6` |
| `how-prices-go-wrong.pdf` | 24 | 423,934 | `0a3783aca24012bc7d190df4b7677d45c04b685542dbabc00cf22a7efa4befb9` |
| `why-correction-fails.pdf` | 32 | 396,561 | `1d9bc048cb040735ab0a75ef105b1290aec45c68474cb0d21f923e8c33735ad3` |
| `the-size-of-the-error.pdf` | 32 | 504,480 | `9b9b8aae2195ff200019480929fc39759ac54f68308f575455877bd00113cd60` |
| `how-long-errors-last.pdf` | 29 | 421,802 | `42d5ff9139cca88eb375108b4c8b564ecd1709af9f73a77a95128af2af314e7b` |
| `the-right-price.pdf` | 25 | 404,066 | `6538f0d445a559d9c403348b08dc654a73eb763b6132764e7e2457ae5b30f0b8` |
| `seeing-a-wrong-price.pdf` | 23 | 390,413 | `b33720aca62459804c5c83b7e0484d27710d231449723d824a28142200246bbe` |
| `a-billion-investors.pdf` | 90 | 930,285 | `7d2ad8b6acbd330a9583285f4f7bf99ba29832743119a95b043af66a8e5de384` |
| `hard-to-beat-and-still-wrong.pdf` | 57 | 712,553 | `08649b26845cb748fd6ff2de1904916f9c570d50df717539e8d594ab83b03ab5` |
| `when-correction-stops.pdf` | 85 | 903,815 | `d779040ce008f51928c3f5fea526792b4d4673f75e38266922e1055b0247f56c` |
| `what-helps.pdf` | 37 | 543,367 | `1b45c3327e3d2cd40ae33d99fc293aa1d8994a4b3b14528745f76313f3a77af1` |
| `who-wins.pdf` | 48 | 644,156 | `24f99193376939db985da8c6010bc472fa0eaff25c44e3efd006f1927cafe0ef` |
| `when-the-terms-change.pdf` | 75 | 827,199 | `45aa514ab5b6c72473e2615f16ddbb91ed70520ca7135e6837db2d8a3cfdf109` |
| `how-long-can-a-mistake-last.pdf` | 59 | 693,810 | `2fef953737c73b2889c0c0a1e6a255d102ff379d52700bb3cc9d64ba6bdf6819` |
| `results-kept-from-the-workshop.pdf` | 78 | 879,180 | `69ec157a44b077f30917827e042ab46aef0c5bad7b2d0601721acdd1e43ecdb7` |
| `the-record.pdf` | 63 | 581,035 | `739ebc7ca96b06bbf629000cdf97213c2ef1ae4beabfa74045b5033969a4b75e` |
| `pay-for-risk-or-a-mistake.pdf` | 41 | 449,158 | `5130660fd8e9a9918b3a5be602c75a58fc206ca051c758e7ab7f08811684ef1c` |
| `how-investors-err.pdf` | 25 | 372,705 | `371d6e2f757f6ee852aac5cf1f76b9578776df4ccf759fce8af21165c1ac2c3a` |
| `how-a-story-moves-a-price.pdf` | 19 | 300,665 | `00dea516531cd8c2532c77dab26effda39870ffe6b491968e024d108e629ef2f` |
| `what-trading-does-to-a-price.pdf` | 24 | 376,947 | `27b6e851786fbc6defb8a73fe244199a8c12285a372111c4a42764dadb64168f` |
| `the-same-thing-at-two-prices.pdf` | 24 | 347,632 | `014a8ded9bb1c902e75cefcedcbc5142ce27b198033c4365776a1e0d809fe746` |
| `absurd-prices.pdf` | 28 | 348,409 | `ef999fa49f1d433d396bfb099c9c0ff69bf9dffc835aee74762dce001e8c20c7` |
| `prices-that-move-without-a-reason.pdf` | 27 | 381,543 | `c9bc244eddf580f978473fc9f14d5b39e4ec3f59a945b5c5cd57da14ba120aa5` |
| `whose-money-corrects-a-price.pdf` | 30 | 352,755 | `7b6747ceaaf0445e684f245cd81d9a7e2c50b478fb60613149a1acf6b17654a4` |
| `markets-side-by-side.pdf` | 45 | 519,632 | `fd5a6f433c2be9be70d7d551fe4ec62b5a00ee2d092b76ead7b07cad2f40cd98` |
| `fast-moves-without-news.pdf` | 15 | 338,584 | `89a46410f6cf7148e36dbf3f7019834f4eb7fbf372e389d820d1870bf75eb699` |
| `winners-and-losers.pdf` | 13 | 317,107 | `150a5ea02481932d2021b98b0efcab1db55b43bd093295a880da2043efc01de2` |
| `learning.pdf` | 19 | 342,669 | `4b0831902f3086ae711e27c784212e978110da21e2405ae46349d575d4bcc56f` |
| `different-markets.pdf` | 10 | 350,493 | `2f4d737d7c96c5d7b235545151c24f0ca1489023a48a0afb1c78a4495ebfd364` |
| `shares.pdf` | 6 | 278,623 | `833c7f75e4aa58139c998c7854e07000bca401e1c738ace82905f126408a3a90` |
| `houses.pdf` | 8 | 290,671 | `26cc6011ebbb853fd995d491f9fe3d7d94a5f29f679726c75868608cab97fdf9` |
| `government-and-corporate-bonds.pdf` | 9 | 300,761 | `a3cff565fbff088c5537d916831505d1cf9d7461db5bd41417f91686dbc88500` |
| `private-firms.pdf` | 4 | 262,205 | `98cf527bcccaa02cefd2a2814e0dd647f33e25b76685d0f63fa32f1dc5501619` |
| `currencies.pdf` | 10 | 300,558 | `7dda4fdeb389fdc1bdebf1b3d386e04b182de238a93765efd89b5c91cec22a65` |
| `crypto-assets.pdf` | 9 | 318,038 | `0201f43a0f5cf2ca0d6df15598140effb50c7bd90aabcf82af192ae2b83f0f6a` |
| `commodities.pdf` | 9 | 308,271 | `e186e51c2dc8545cc74d5c5310b34f70de33d2c686029b9a7f2952b3afb3f379` |
| `options.pdf` | 9 | 301,418 | `1361fb7b546b14a3e08e62b5e7c8de3de0288e0d43c1d8b913c004cecabddcf2` |
| `betting-and-prediction-markets.pdf` | 9 | 294,750 | `4cd53aa29e7da4e1c8a327c0022bd249540755b1b60c7cfe89e145328b1b0e4f` |
| `remedies.pdf` | 22 | 409,727 | `cc4c2f9316935c1bb9ea8351094dea1c0fd2ff123e13349584c35d03cd5dd2f1` |
| `open-questions.pdf` | 21 | 405,134 | `ace0879c400e36f169232bcd59c276863f60248d3b7bef9cf0adcc47d444dd37` |
| `do-markets-learn.pdf` | 19 | 349,671 | `b8b2f5e5326f7b630b2cb0b4f20b2f7b070c3ac966069d20decb117dee05c732` |
| `what-is-a-coin-worth.pdf` | 17 | 341,130 | `c8f725452359f3cd9011b05b6efbd693e3445940b16141cdeefb14663f133e2a` |
| `what-is-a-barrel-worth.pdf` | 18 | 274,876 | `d62f57bcfa586d18d3afadeda068d660c241f7e9a92b272c1df517b0374209c3` |
| `can-an-option-be-too-dear.pdf` | 14 | 349,722 | `72b374eb52c32720cc0a040fe62016aaae52d0ce63c5531989585f0d29477232` |
| `do-bettors-get-the-odds-right.pdf` | 14 | 286,264 | `9e1181f67d8eda3289dfd2974b6c4132c7f2f51eedebc4dbc420ee612e71e22e` |
| `why-do-exchange-rates-move.pdf` | 15 | 336,855 | `682a77abeba09f8ddc54c71ac0d8fd0b80508760cfa72ca5e06bc0e0986d5e7e` |
| `the-theory-as-one-book.pdf` | 1318 | 7,898,663 | `13377875bea431b51ebd07de02bfcaa2a43a5faf0f38b03427e9ff55a7611974` |
| `the-core-text.pdf` | 91 | 887,852 | `33bf9c96ad7c85593479c687ad7068a44f84e62427721f5a3449bf6fe36f7299` |
| `the-new-results.pdf` | 222 | 1,756,592 | `c89ffaac9db1ac7f76a8adf38bf271d5c9e0f63a3aeddcec806823461db4cbfa` |
| `the-theory-part-1-the-four-laws.pdf` | 220 | 1,754,295 | `f2b6e443810f1731e46eeb475ea0a471b6c54e5da602e9d95976d2199a221f8b` |
| `the-theory-part-2-strategic-trade.pdf` | 258 | 2,042,616 | `a88b3f77e9b80e6bb2e75d05de722c9da1eba5289e4443648a1d9e35f541c738` |
| `the-theory-part-3-a-market-that-pays-all-its-bills.pdf` | 125 | 1,235,431 | `4f9bf5b2860e5e59c8e9ae93d875416522634e9dca2ac694e84bb535f7f52462` |
| `the-theory-part-4-contracts-for-trading-capacity.pdf` | 167 | 1,473,629 | `26bc06813bbf5eefcd0b389170ffc13603ecda7ea80d7ed10aad3da4a0f5daa8` |
| `the-theory-part-5-the-cost-of-trading.pdf` | 259 | 1,960,542 | `2bea2c0d15ddd19570415904b086a1e90f55971b55a1e9299bd79188a4397215` |
| `the-theory-part-6-news-that-jumps.pdf` | 77 | 857,126 | `e356c46868ebf3a986c07e6d71600e5f5f3fc2fca505bb97057c185a0a9df4a5` |
| `the-theory-part-7-the-watched-agent.pdf` | 31 | 552,404 | `7630538be0f08cf28fa859afe1946dd8ad04e49bb96d11f0325e145286630101` |
| `the-theory-part-8-audits-and-penalties.pdf` | 125 | 1,240,006 | `af4ba35985a240c3732210c1b74ef788bd74f4ceb2bc8174cb01bb381d42dd87` |
| `the-theory-part-9-measurement.pdf` | 56 | 733,748 | `10b50f930b1818c2a94790972b73861b3936f6e2dfbe254017f97958d2d14d60` |

Registers: `releases/claims/`.
The version DOI of v51.2 is `10.5281/zenodo.25635572`; Zenodo assigns that of v52.0 after the release. The concept DOI
`10.5281/zenodo.25565264` resolves to the latest archived edition.
