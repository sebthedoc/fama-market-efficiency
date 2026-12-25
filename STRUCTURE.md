# How this repository is arranged

The project seeks a theory that explains both what drives market prices towards the right value and why they can still stay wrong for a long time. The repository is arranged around that aim.

There is one monograph, written for a human reader. Its chapters follow the life of a wrong price: what a right price would be, how a price goes wrong, why nobody corrects it, how large and how long the error gets, who pays, and what can be done. The list of chapters, with the state of each, is on the [contents page](monograph/README.md).

## Folders

| Folder | What stands in it |
|---|---|
| [`monograph/`](monograph/) | One folder for each chapter. Its page gives the question, what is known, what we add and what is open. `background/` holds the older texts that the chapter draws on, each as a PDF with its source and programs in the folder of the same name. `common/` holds what the texts share. |
| [`proofs/`](proofs/) | Proofs at full precision: the book in nine parts, the core text, the new results, the appendices, and the parts checked by Lean. |
| [`verification/`](verification/) | The ledger of what has been checked, when and how, and by which AI where that was recorded, and the programs behind computed steps. |
| [`findings/`](findings/) | Results that came up on the way. Most do not answer the question; chapters point to the parts that do. |
| [`releases/`](releases/) | A note for each edition, the change log, the registers of claims, evaluations of old editions, and tables from old file names to new ones. |
| [`docs/`](docs/) | The web site. |

Older addresses, such as those in `how-wrong/` or `lean/`, are explained in [`releases/OLD_ADDRESSES.md`](releases/OLD_ADDRESSES.md).

## Rules

- A result has one home: the chapter whose question it answers. Other chapters point to it.
- Every claim says whether it is known (with the source), ours (with the place of the proof) or open.
- The chapters give the statement, the reason in words, an example and the limits. The full proofs are in `proofs/`.
- The names of the PDFs carry no version. The whole repository has one edition number and one date. Old editions are kept as [releases](https://github.com/sebthedoc/the-price-of-being-right/releases) and on Zenodo.
- PDFs are built from the sources. Figures on the front page and the site are written by a program.
- Folders are named by subject and not by number, so that a chapter can be added or moved without renaming the others.

## What is not done yet

The chapters are being put together out of the older texts, one at a time. Chapters 2, 3, 4, 5, 6, 7 and 8 are written as one text each, and Chapter 1 is being rewritten. The pages of the others say which sections to read. How to take part is in [`CONTRIBUTING.md`](CONTRIBUTING.md).
