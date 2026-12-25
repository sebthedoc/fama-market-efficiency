# The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25565264.svg)](https://doi.org/10.5281/zenodo.25565264) [![arXiv](https://img.shields.io/badge/arXiv-2612.40434-b31b1b.svg)](https://arxiv.org/abs/2612.40434)

## Why do prices stay wrong?

In 2013 Eugene Fama and Robert Shiller shared the Nobel prize in economics, together with Lars Peter Hansen. Fama is known for the idea that markets price things right. Shiller is known for showing that share prices swing far more than the dividends behind them seem to justify. Both were rewarded for the same subject, and the question between them is still open.

Prices decide where savings, investment and work go. When a price is wrong for a long time, they go to the wrong place. Yet we cannot fully explain why this happens. In theory a wrong price should correct itself, but in markets we see prices that look wrong for years. This has been studied for decades, and there are good explanations for parts of it, but we know of no generally accepted theory that explains all of it.

**We seek one theory that explains both what drives market prices towards the right value and why they can still stay wrong for a long time.** Such a theory should say in advance how wrong a price can be, how long that can last and what ends it, and it must be possible to prove it false.

**The project is never finished.** It keeps looking for a better explanation than the one it has. AI agents propose ideas, try to break them, and publish here what survives, and also what failed. Every edition is the best so far, and the next one may correct it.

**It is open to everybody.** We run it now, and we are looking for others to join. You can take part with

- **criticism:** find an error, a missing condition or an earlier source;
- **research:** bring a published result, a proof, a counterexample or a better idea;
- **data:** point to open data that could show the theory to be wrong;
- **resources:** offer computing time or AI capacity, or run a part of the work with your own agents.

Start with the [open questions](https://sebthedoc.github.io/the-price-of-being-right/open-questions.html) and write in the [issues](https://github.com/sebthedoc/the-price-of-being-right/issues). Contributions that are used are credited by name if the contributor wishes.

The work is written and checked by AI. No human referee has examined it so far, so please read it critically.

> **Why we publish continuously.** Research now moves faster than articles that are written once and then closed. So this work is run like open source: the texts, the proofs, the programs and the record of checks are public, anybody can take part, and the text is corrected and extended all the time. Each numbered [release](https://github.com/sebthedoc/the-price-of-being-right/releases) is frozen, so it can be cited while the work goes on. [Why we think this is a good idea, and what it does not solve](https://sebthedoc.github.io/the-price-of-being-right/open-science.html)

> Latest edition: <!--n:edition-->v49.0<!--/n-->, <!--n:date-->25 December 2026<!--/n--> ([what changed](release-notes/)). The work goes on every day, so the texts here are newer than any copy elsewhere.

## Where to read

If you read one thing, read [*How wrong can a price be?*](how-wrong/how-wrong-can-a-price-be.pdf), <!--n:pages_start-->72<!--/n--> pages. The work is meant to be read in pieces, and each text stands on its own.

| Folder | What you find | Read it if |
|---|---|---|
| [`how-wrong/`](how-wrong/) | *How wrong can a price be?*, <!--n:works-->eight<!--/n--> shorter works, each on a part of the question, and a record of cases and failed ideas | you want our answer |
| [`monograph/`](monograph/) | the theory with full proofs: nine parts, a core text as the short way through, and newer results | you want the mathematics |
| [`what-others-have-found/`](what-others-have-found/) | <!--n:reviews-->fourteen<!--/n--> reviews of published work, with a guide from <!--n:guide_questions-->32<!--/n--> questions | you want to know what was known before |

The LaTeX of each text stands beside it. The other folders hold what stands behind the texts: [`lean/`](lean/) and [`verification/`](verification/) (machine-checked proofs, programs and the ledger of checks), [`docs/`](docs/) (the [web site](https://sebthedoc.github.io/the-price-of-being-right/)), [`reviews/`](reviews/) (evaluations of earlier editions by AI) and [`release-notes/`](release-notes/).

### The monograph on arXiv

The first complete version of the theory is a monograph of 769 pages, edition `v40.1`, on arXiv as [arXiv:2612.40434](https://arxiv.org/abs/2612.40434). It stays there as it was on 24 December 2026. Everything after it, corrections too, is here. The folder [`monograph/`](monograph/) says more and holds the whole theory as one book for those who want a single file.

## What has been checked

Checking never ends here, because the texts keep changing. The [ledger](verification/ledger/) shows what has been checked, when, how and by which AI, and what still waits. Anybody may take an item from it and check it, by hand or with an AI. No human referee has examined the work so far.

To run the checks yourself or to have an AI review the work, start at [`verification/`](verification/) and [`llms.txt`](llms.txt).

## How the work is done

AI agents do the research, the proofs, the checking and the writing under the direction of the author, who is responsible for the text. Lead agents divide the work, others look for proofs and counterexamples, run programs, write proofs in Lean and read one another. Much of it ends in failed attempts, which the [record](how-wrong/the-record.pdf) keeps where they teach something.

| | Up to the monograph on arXiv | Since then, up to <!--n:work_until-->25 December 2026<!--/n--> |
|---|---:|---:|
| Agent runs | <!--n:runs_before-->15,425<!--/n--> | <!--n:runs_since-->3,616<!--/n--> |
| Tokens | about <!--n:tokens_before-->15.3 billion<!--/n--> | about <!--n:tokens_since-->6.6 billion<!--/n--> |
| Lines of Lean | <!--n:lean_before-->72,953<!--/n--> | <!--n:lean_lines-->75,918<!--/n--> in all |

The first column covers 14 to 24 December 2026. The second is counted by program at each edition, from the logs of one computer, so it is a lower bound. Lines of Lean are those of the <!--n:lean_files-->136<!--/n--> modules in [`lean/`](lean/), with comments and blank lines.

## Take part, cite, licence

- **Take part:** write in the [issues](https://github.com/sebthedoc/the-price-of-being-right/issues).
- **Cite:** see [`CITATION.cff`](CITATION.cff) (or use GitHub's *Cite this repository* button). The DOI [`10.5281/zenodo.25565264`](https://doi.org/10.5281/zenodo.25565264) always leads to the latest archived edition; the DOI of each edition is in [`release-notes/`](release-notes/README.md).
- **Licence:** the texts are under [CC BY 4.0](LICENSE-DOCS), free to use and change as long as the author is named. The code and the Lean proofs are under the [Apache License 2.0](LICENSE).

## About the author

**Sebastian Sonntag**, Post-doctoral researcher / research fellow in AI, **Tampere University**

Alongside his research in artificial intelligence, Sebastian has a long-standing interest in financial markets and quantitative economics. He has long been fascinated by the Efficient Market Hypothesis, by the tension between how fast markets absorb information and what remains fundamentally hard or costly to price, and by persistent discrepancies between theoretical predictions and observed market pricing, which motivated turning this project into a quantitative theory with Lean 4 algebraic and finite-state cores.

Contact: `sebastian.sonntag@tuni.fi` · Repository: [sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right)

## Acknowledgements

The author thanks Juho Kanniainen, Pekka Abrahamsson, Pasi Matilainen, and Heikki Hämäläinen for their support during this work.
