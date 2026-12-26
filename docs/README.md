# Companion site, edition v53.14

| Page | Contents |
|---|---|
| [Overview](index.html) | The opening, the text to begin with, the fourteen chapters with their state, ways to the proofs, the ledger, the findings and the releases |
| [The monograph](chapters/index.html) | The contents page, and a page for each chapter in `chapters/` |
| [Open questions](open-questions.html) | What is open, and where this is going |
| [How it is checked](checked.html) | What has been checked, and how to test the work |
| [Open science](open-science.html) | Why the work is published continuously, and how to cite it |
| [Releases](history.html) | What changed, and corrections |
| [Background](background.html) | The older pages, the complete book, the longer texts, the nine parts and the four laws |

The older pages keep their addresses; [Background](background.html) lists them. `the-theory-as-one-book.pdf` is the complete book, a copy of the one in `../proofs/`.

Nobody writes in `chapters/` by hand. Its pages are made from `../monograph/README.md` and the README of each chapter. The figures, the list of chapters, the recommended text, the menu and the edition at the foot of each page are made by program too. After a change in a README run `python3 verification/readme_figures.py --write` in the root of the repository; `make verify-docs` fails if the site is behind.
