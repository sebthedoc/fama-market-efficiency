# Verification ledger

One verification for each result. This ledger records what was verified, when, by which AI and with what verdict, so
that nothing is verified twice and everybody can see what is not verified.

- `ledger.jsonl`: the records, one per line. It only grows.
- `TABLE.md`: the same as a table, made by the program.
- `ledger.py`: look up, add, check. It needs only Python.

## The rule

1. Before any verification: `python3 verification/ledger/ledger.py todo ITEM ...`. Only the items that it prints are verified.
2. An item that is `verified`, or `passed, not tied to the public text`, is not verified again. It returns to the list only when its text or program changes (for a
   `verified` item the ledger notices, by a fingerprint of the statement with its proof, or of the program; for the other state nobody is told, so compare the texts before you build on such an item), when a result on which it rests
   turns out false, or when an error is found in it.
3. After the verification the record is added at once, also when the verdict is bad.
4. A repair is verified for the changed part only.
5. A record whose verdict is not `pass` gets a field `after`: what became of the finding, with `outcome` and `where`
   (file and label, or commit), and for a change that was not read again `scope`: `statement`, `proof`, `number` or
   `wording`. The outcome `not found in the published text` is for a search that found no
   counterpart, with what was searched in `where`; `not known` is for what was not searched. It is a comparison of texts, not a new judgement of the mathematics. For records
   published without it, the same stands in `after.json`, by record id.

| State | Meaning |
|---|---|
| `verified` | the last record of each kind is a pass, or its finding was corrected and read again, and the public text or program with a fingerprint is unchanged |
| `passed, not tied to the public text` | the same verdicts, but no record that counts has the fingerprint of a public text or program, so the ledger cannot tell whether the text has changed since; `todo` does not print it. A record with the public fingerprint, made after a comparison of the texts, makes it `verified` |
| `changed` | passed, but the text or program is no longer the same |
| `repaired, not read again` | the change asked for is in the text; nobody has read it. `todo` prints it: read the changed part only |
| `repaired, wording only` | only wording was changed, no statement, proof or number; needs no reading, `todo` does not print it |
| `withdrawn` | the statement or sentence was removed |
| `not found in the published text` | the published sources were searched and have no counterpart; not shown to have been published and removed; needs no reading, `todo` does not print it |
| `open` | the text is unchanged, or it is not known what became of the finding |
| `partial` | not all was checked; nothing to change in the text |
| `repair`, `failed` | a finding that has not been followed up yet; it may already be repaired |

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

Records are not edited. One exception was made on 25 December 2026: in thirteen records (V-08780, V-08796 to V-08805, V-08981
and V-08982) one statement each was reworded, to take out remarks on drafts that had been made in private. No verdict, target
or time was changed, and the old wording stays in the history of the repository.
