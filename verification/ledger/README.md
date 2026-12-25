# Verification ledger

One verification for each result. This ledger records what was verified, when, by which AI and with what verdict, so
that nothing is verified twice and everybody can see what is not verified.

- `ledger.jsonl`: the records, one per line. It only grows.
- `TABLE.md`: the same as a table, made by the program.
- `ledger.py`: look up, add, check. It needs only Python.

## The rule

1. Before any verification: `python3 verification/ledger/ledger.py todo ITEM ...`. Only the items that it prints are verified.
2. An item that is `verified` is not verified again. It returns to the list only when its text or program changes (the
   ledger notices, by a fingerprint of the statement with its proof, or of the program), when a result on which it rests
   turns out false, or when an error is found in it.
3. After the verification the record is added at once, also when the verdict is bad.
4. A repair is verified for the changed part only.

Building the texts and checking links and checksums before a release is not verification of results. It takes minutes, is
done for the whole package each time and is recorded once per edition.

## A record

| Field | Meaning |
|---|---|
| `item` | stable name: the label of the statement, or `program:` and the path, or `edition:` and the version |
| `title` | what it is, in words |
| `kind` | `proof-read`, `own-derivation`, `program-run`, `lean`, `source-check`, `numbers` or `build` |
| `when` | date and time with zone; `when_note` says if only the day, or the time of the report, is known |
| `by` | `model`, and if known `harness`, `role` and whether the reader was another than the author; "not recorded" where nobody wrote it down |
| `verdict` | `pass`, `pass-with-changes`, `partial` or `fail` |
| `statements` | everything that the verification said, in short sentences |
| `targets` | files (and labels) with their fingerprint at that time; `repo: working` marks a working text that is not published here, which is compared only if `FAMA_WORKING` names its directory |
| `version` | edition or commit that was verified |
| `backfilled` | true if the record was written later from an older report |

## Limits

The verifiers are AI systems. A record is not human peer review. The ledger was begun on 25 December 2026; earlier
verifications are being added from their reports. Until that is done, an item without a record may have been
verified, and the reports have to be searched before it is verified again.
