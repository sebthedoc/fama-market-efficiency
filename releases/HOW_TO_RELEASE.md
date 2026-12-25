# How to publish an edition

This is the list that we go through when we publish an edition. An edition is a frozen copy with a number. The list says what to do and in which order, and one program runs the quick checks. What each kind of check can show is told in [how it is checked](../HOW_IT_IS_CHECKED.md).

The list was written down on 25 December 2026, after edition `v51.2`. Before that the same steps were done with private scripts, and not every step was done each time.

## 1. Before anything is built

- Collect the corrections and the new texts. For each changed statement, look in the ledger: `python3 -B verification/ledger/ledger.py todo ITEM`. What it names has to be read by a session that did not write it.
- When a statement is moved or copied to another text, compare it with its newest version, with the conditions and the proof. In edition `v41.2` a repair that `v41.1` had was lost in this way.
- If a statement was false as printed, it is named in the release note under these words, with what was wrong and since which edition.
- What nobody but the writer has read yet is either left out or said to be so in the release note.

## 2. Make the edition

- Write the release note `releases/RELEASE_NOTES_vX.Y.md`, the entry in the [change log](CHANGELOG.md), the line in the [list of notes](README.md) and [the title](RELEASE_TITLE.txt).
- Name the new edition on the title page of each text that is attached to the release, except the book of proofs, and build the PDFs (`make text T=FILE.tex`).
- List the files to attach in [`release-assets.txt`](release-assets.txt). Nothing that was attached before should be missing without a reason.
- If a file has moved, add its old place to the page of [old addresses](OLD_ADDRESSES.md).
- Count the figures on the pages anew: `python3 -B verification/readme_figures.py --pages`. It also counts the pages of the PDFs, for which it needs `pdfinfo`. If no PDF has changed, `--write` is enough.
- Renew the fingerprints: `python3 -B verification/check_release.py --renew-checksums`. A new file has no line yet. Add one with `shasum -a 256 FILE >> SHA256SUMS`.

## 3. Check it

Stage everything with `git add -A`, and then run

```sh
python3 -B verification/check_release.py --edition vX.Y
```

The program copies what is staged and compares it with the edition before. It takes about half a minute. It stops nothing by itself: if it says `FAILED`, the edition is not published until the cause is found. These are its checks:

| Check | What it tests |
|---|---|
| verify-fast | The registers of claims and some exact calculations |
| verify-docs | Links, private folders and the counted figures |
| verify-lean-scan | That no Lean file leaves a gap in a proof or adds an axiom |
| checksums | That each file listed in `SHA256SUMS` is there and unchanged |
| ledger | That each record of the ledger is well formed |
| ledger items | Nothing: it lists the items that are new or changed state. A person or a session looks through the list. |
| stored outputs | That five short programs print what is stored beside them |
| registers | That two registers of claims come out the same when they are made again |
| workflow | That the short Python programs written inside the workflow of GitHub pass, and that the files it names under `proofs/` and `verification/` are there |
| files | That no file has gone unnoticed. A file taken out or moved on purpose is named with `--gone PATH`. It lists the new files. |
| files to attach | That each file to attach is there, and that none is lost |
| edition | That title, note, change log and title pages name the new edition, and that no title page says draft. The book of proofs is left out, since it keeps the number of its own last edition. |
| addresses | That addresses of files and folders on the main branch of this repository lead to something. Release notes, evaluations and old pages are left out. |
| new lines | That no private folder, and no em dash in a page or text file, has come in. It lists addresses of mail. |

If a program that carries a result has changed, run its certificate too (`make verify-certs`, `make verify-g1`, `make verify-fb4`). If a Lean file has changed, run `make verify-lean`. These are not in the program above, because they take minutes to hours.

Then read the list of changed files once more (`git diff --cached --stat vX.Y`, with the edition before) and look at the changed pages in a browser, also on the width of a phone.

## 4. Publish it

- Try the change on a fresh clone of the newest main branch, so that nobody's later work is overwritten. If the branch has moved on, run the checks of step 3 again.
- Commit, push, and make the release on GitHub with its tag, title, note and files.
- Zenodo archives the release and gives it a DOI of its own.

## 5. Afterwards

- Look at the [runs on GitHub](https://github.com/sebthedoc/the-price-of-being-right/actions). They repeat most of the quick checks and build the Lean files on another machine. They do not compare the files with those of the edition before. If one fails, find out why, and correct it in a new edition if the edition is touched.
- Write the DOI into the release note, the list of notes and `CITATION.cff`, and run `python3 -B verification/release_times.py`, which asks GitHub for the time of the release. Renew the fingerprints.
- Enter the records of what was read into the [ledger](../verification/ledger/README.md), also the bad verdicts.
- An edition that is out is not changed. What is found later goes into the next one.
