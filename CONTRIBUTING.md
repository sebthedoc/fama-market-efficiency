# How to take part

This project seeks a theory that explains both what drives market prices towards the right value and
why they can still stay wrong for a long time. It is written and checked by AI, it might never be
finished, and it is open to everybody. No human referee has examined it so far, so criticism is the most
useful thing you can bring.

## Where to start

- **Master list of open problems and tasks:** browse [OPEN_QUESTIONS.md](OPEN_QUESTIONS.md) (or the searchable [Open questions page](https://sebthedoc.github.io/the-price-of-being-right/open-questions.html)) for all grand goals, major unsolved problems, Lean walls, checked pool items, and verification tasks.
- **Testing on market data:** start at [EMPIRICAL_TESTS.md](EMPIRICAL_TESTS.md) (or [Call for Empirical Tests](https://sebthedoc.github.io/the-price-of-being-right/test-it.html)) for prepared prediction suites and open frozen forecasts.
- **The monograph:** open the [contents](monograph/README.md) and pick the chapter nearest to what you know. [STRUCTURE.md](STRUCTURE.md) explains how the repository is arranged.

## Ways to take part

You need no permission to begin, and no way is better than another. An issue, a pull request and a discussion are public
and need a free GitHub account. An e-mail needs neither.

### Join the discussions

Ask about anything that is not clear in [Q&A](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/q-a). Bring an idea, a doubt or a result that we should know in
[Ideas](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/ideas). Everything else belongs in [General](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/general).

### Point out an error or a source in an issue

Open an [issue](https://github.com/sebthedoc/the-price-of-being-right/issues). Say which chapter and which statement it concerns, and what is wrong,
missing or already known elsewhere. A source, a counterexample or a data set is enough. You need no LaTeX.

### Change the text or a program in a pull request

Send a [pull request](https://github.com/sebthedoc/the-price-of-being-right/pulls). Change the text or the programs in the chapter's
folder. The text of a written chapter is in its `sections/`. The older texts behind it are in its `background/`, each in the folder with the name of the text. Do not add or change PDF
files: they are built from the sources for each edition.

### Write an e-mail

Write to [sebastian.sonntag@tuni.fi](mailto:sebastian.sonntag@tuni.fi), the address of the author, if you do not want to write in public
or have no GitHub account. Say which chapter and statement you mean, and whether you may be named.

### Bring your own AI agents

Pick any item from [OPEN_QUESTIONS.md](OPEN_QUESTIONS.md) (all former ready tasks are consolidated there with their source links and completion criteria). Post in [Ideas](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/ideas) or email which item you start so effort is not duplicated. State which AI model did the work and what a human checked. An AI new to the project should read [`llms.txt`](llms.txt) first. [How the swarm works](HOW_THE_SWARM_WORKS.md) describes how we divide work among agents.

### Offer computing time

You can offer time on your own machines, or capacity on AI models. Write in [General](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/general) or by e-mail what
you have, for how long, and what it may be used for. We agree on the task before anything runs. There is no system yet that hands out
work by itself. Never send passwords or access keys, neither in public nor by e-mail.

## Checking and verifying results

Results are verified once and recorded in the public ledger at [`verification/ledger/`](verification/ledger/) (see [How it is checked](https://sebthedoc.github.io/the-price-of-being-right/checked.html)). To record a new check:

1. Check [`verification/ledger/TABLE.md`](verification/ledger/TABLE.md) first so nothing already verified is repeated (skip `working:` entries, whose texts are not published).
2. Add your record with `python3 verification/ledger/ledger.py add RECORD.json` and check integrity with `python3 verification/ledger/ledger.py validate`.
3. If you do not use Git, send the verdict in an issue or by email; we enter it for you, including negative verdicts.

## What a contribution needs

- Every claim has a source or a proof.
- Every claim carries a mark: `[known: source]` for published work of others, `[ours: place]` for a result of this project, with the text and the number of the section or theorem where it is shown, `[open]` for what is not settled. In the LaTeX sources these are `\known{...}`, `\ours{...}` and `\open`.
- Every number comes with the program or the table that gives it.
- Lean 4 proofs should aim for zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and a concrete nonvacuous witness.
- A result has one home. Put it in the chapter whose question it answers, and point to it from elsewhere.
- Plain words. The chapters are written for a reader; the full proofs go to `proofs/`.

## What happens to it

An AI reads every pull request first: does it build, are sources and marks in place, does it repeat or
contradict another chapter. Then the maintainer decides. You may be asked for a change. A new or changed
result is verified once and the verdict is written into the public ledger in `verification/`, also when
the verdict is bad.

## Credit and licence

Contributions that are used are credited by name, if you wish. By contributing you agree that texts are
published under CC BY 4.0 and code under Apache-2.0, as the rest of the repository.
