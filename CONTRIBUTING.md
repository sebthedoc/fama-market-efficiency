# Contributing

See [`STRUCTURE.md`](STRUCTURE.md) for how the repository is organised.

This project seeks a theory that explains both what drives market prices towards the right value and
why they can still stay wrong for a long time. It is written and checked by AI, it is never
finished, and it is open to everybody. No human referee has examined it so far, so criticism is the most
useful thing you can bring.

## Where to start

The monograph follows the life of a wrong price, one chapter for each question. Open `monograph/README.md`,
pick the chapter nearest to what you know, and read its `README.md`: it gives the question, the state of
the chapter and its open questions. The chapter `open/` collects what nobody has answered yet.

## Two ways to contribute

Without LaTeX. Open an issue. Say which chapter and which statement it concerns, and what is wrong,
missing or already known elsewhere. A source, a counterexample or a data set is enough.

With a pull request. Change the text or the programs in the chapter's
folder. Until the chapter is written, the sources are in its `background/`, in the folder with the name of the text. Do not add or change PDF
files: they are built from the sources for each edition.

## What a contribution needs

- Every claim has a source or a proof.
- Every claim carries a mark: `[known: source]` for published work of others, `[ours: place]` for a result
  of this project with a pointer into `proofs/`, `[open]` for what is not settled.
- Every number comes with the program or the table that gives it.
- A result has one home. Put it in the chapter whose question it answers, and point to it from elsewhere.
- Plain words. The chapters are written for a reader, the full proofs go to `proofs/`.

## What happens to it

An AI reads every pull request first: does it build, are sources and marks in place, does it repeat or
contradict another chapter. Then the maintainer decides. You may be asked for a change. A new or changed
result is verified once and the verdict is written into the public ledger in `verification/`, also when
the verdict is bad.

## Credit and licence

Contributions that are used are credited by name, if you wish. By contributing you agree that texts are
published under CC BY 4.0 and code under Apache-2.0, as the rest of the repository.
