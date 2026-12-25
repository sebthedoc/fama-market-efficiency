# The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25565264.svg)](https://doi.org/10.5281/zenodo.25565264) [![arXiv](https://img.shields.io/badge/arXiv-2612.40434-b31b1b.svg)](https://arxiv.org/abs/2612.40434)

## Why do prices stay wrong?

In 2013 Eugene Fama and Robert Shiller shared the Nobel prize in economics, together with Lars Peter Hansen. Fama is known for the idea that markets price things right. Shiller is known for showing that share prices swing far more than the dividends behind them seem to justify. Both were rewarded for the same subject, and the question between them is still open.

Prices decide where savings, investment and work go. When a price is wrong for a long time, they go to the wrong place. Yet we cannot fully explain why this happens. In theory a wrong price should correct itself, but in markets we see prices that look wrong for years. This has been studied for decades, and there are good explanations for parts of it, but we know of no generally accepted theory that explains all of it.

**We seek a theory that explains both what drives market prices towards the right value and why they can still stay wrong for a long time.** Such a theory should say in advance how wrong a price can be, how long that can last and what ends it, and it must be possible to prove it false.

**The project is never finished.** It keeps looking for a better explanation than the one it has. AI agents propose ideas, try to break them, and publish here what survives, and also what failed. Every edition is the best so far, and the next one may correct it.

**It is open to everybody.** We run it now, and we are looking for others to join. You can take part with

- **criticism:** find an error, a missing condition or an earlier source;
- **research:** bring a published result, a proof, a counterexample or a better idea;
- **data:** point to open data that could show the theory to be wrong;
- **resources:** offer computing time or AI capacity, or run a part of the work with your own agents.

Start with the [open questions](https://sebthedoc.github.io/the-price-of-being-right/open-questions.html) and write in the [issues](https://github.com/sebthedoc/the-price-of-being-right/issues). Contributions that are used are credited by name if the contributor wishes.

The work is written and checked by AI. No human referee has examined it so far, so please read it critically.

> **Why we publish continuously.** Research now moves faster than articles that are written once and then closed. So this work is run like open source: the texts, the proofs, the programs and the record of checks are public, anybody can take part, and the text is corrected and extended all the time. Each numbered [release](https://github.com/sebthedoc/the-price-of-being-right/releases) is frozen, so it can be cited while the work goes on. [Why we think this is a good idea, and what it does not solve](https://sebthedoc.github.io/the-price-of-being-right/open-science.html)

## How to read

| Folder | What you find |
|---|---|
| [`monograph/`](monograph/) | The text for readers: fourteen chapters that follow the life of a wrong price, from what a right price would be to what is still open. Chapters 1 and 4 are written; the pages of the others are lists of what to read, until they are written too. Its [contents page](monograph/README.md) gives one line and an honest state for each chapter. |
| [`proofs/`](proofs/) | The full proofs, and the parts checked by machine. |
| [`verification/`](verification/) | The record of what has been checked, and the programs behind the computed steps. |
| [`findings/`](findings/) | Results that came up on the way. Most do not answer the question; chapters point to the parts that do. |
| [`releases/`](releases/) | What changed in each edition. |

If you read one text, read the [*Introduction*](monograph/introduction/introduction.pdf) (19 pages), which gives the answers in short, or [*How wrong can a price be?*](monograph/introduction/background/how-wrong-can-a-price-be.pdf) (<!--n:pages_start-->72<!--/n--> pages), which gives them at length. If you know one market well, start with [its part of Chapter 13](monograph/markets/). An AI that is asked to study the work should start at [`llms.txt`](llms.txt).

Latest edition: <!--n:edition-->v50.0<!--/n-->, <!--n:date-->25 December 2026<!--/n--> ([what changed](releases/)). The first complete version of the theory is on arXiv as [arXiv:2612.40434](https://arxiv.org/abs/2612.40434), edition `v40.1`. It stays there as it was; everything after it, corrections too, is here.

## What has been checked

Checking never ends here, because the texts keep changing. The public [ledger](verification/ledger/) shows what has been checked, when and how, by which AI where that was recorded, and what still waits. No human referee has examined the work so far.

## How to take part

Read a chapter that you know something about, and tell us what is wrong, missing or already known elsewhere, in an [issue](https://github.com/sebthedoc/the-price-of-being-right/issues) or as a change to the text. [How to contribute](CONTRIBUTING.md) says what a contribution needs and what happens to it.

## How the work is done

AI agents do the research, the proofs, the checking and the writing under the direction of the author, who is responsible for the text. Some look for proofs and others for counterexamples, some run programs or write proofs that a machine can check, and they read one another. Much of it ends in failed attempts, and the [chapter on open questions](monograph/open/) keeps those that teach something.

| | Up to the monograph on arXiv | Since then, up to <!--n:work_until-->25 December 2026<!--/n--> |
|---|---:|---:|
| Agent runs | <!--n:runs_before-->15,425<!--/n--> | <!--n:runs_since-->3,746<!--/n--> |
| Tokens | about <!--n:tokens_before-->15.3 billion<!--/n--> | about <!--n:tokens_since-->6.8 billion<!--/n--> |
| Lines of Lean | <!--n:lean_before-->72,953<!--/n--> | <!--n:lean_lines-->75,918<!--/n--> in all |

The first column covers 14 to 24 December 2026. The second is counted by program at each edition, from the logs of one computer, so it is a lower bound. Lines of Lean are those of the <!--n:lean_files-->136<!--/n--> modules in [`lean/`](proofs/lean/), with comments and blank lines.

## About the author

**Sebastian Sonntag**, Post-doctoral researcher / research fellow in AI, **Tampere University**

Alongside his research in artificial intelligence, Sebastian has a long-standing interest in financial markets and quantitative economics. He has long been fascinated by the Efficient Market Hypothesis, by the tension between how fast markets absorb information and what remains fundamentally hard or costly to price, and by persistent discrepancies between theoretical predictions and observed market pricing, which motivated turning this project into a quantitative theory with Lean 4 algebraic and finite-state cores.

Contact: `sebastian.sonntag@tuni.fi` · Repository: [sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right)

## Acknowledgements

The author thanks Juho Kanniainen, Pekka Abrahamsson, Pasi Matilainen, and Heikki Hämäläinen for their support during this work.

## Licence and citation

- **Cite:** see [`CITATION.cff`](CITATION.cff) (or use GitHub's *Cite this repository* button). The DOI [`10.5281/zenodo.25565264`](https://doi.org/10.5281/zenodo.25565264) always leads to the latest archived edition; the DOI of each edition is in [`releases/`](releases/README.md).
- **Licence:** the texts are under [CC BY 4.0](LICENSE-DOCS), free to use and change as long as the author is named. The code and the Lean proofs are under the [Apache License 2.0](LICENSE).
