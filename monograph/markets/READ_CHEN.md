# Chen, Kelly and Wu (2020) in Chapter 13, judged again

25 December 2026, by an AI (Claude Opus 5.6). I did not give the first verdict. No search was made. Copy read: conference draft of December 2017, `~/evidence-downloads/markets/F/chenkellywu2020/a.pdf`, text pp. 1 to 24, Tables 1 to 3 and 6 to 9 and Appendix A; not the printed article, whose figures may differ. The folder `not-corrected/chenkellywu2020` holds only a web page and no paper. Pages here are the printed ones; the file has one more. Sums marked "ours" are worked out from printed figures.

## Verdict

*The study: from "in line with it" to "mixed".* *The whole result, 13.F1: "mixed", as before.* The study counts of 13.F1 become 0 in line, 3 mixed, 3 cannot tell. No study is then in line with the first account.

## What the study prints on acting

| Asked | Printed? | Where |
|---|---|---|
| Trading costs after the loss | No. The gap between buying and selling prices is used once, to choose firms for comparison before the loss | p. 8; Table 1, p. 28 |
| Cost or ease of selling short after the loss | No | |
| Amount sold short after the loss | No. It is only used to sort the firms into two groups | pp. 23-24; Table 9, p. 42 |
| Number of hedge funds, or of others who correct | No | |
| What hedge funds held before the news | Yes. It came to go more with the news that followed: 0.091 (standard error 0.039). On average it did not clearly change: 0.055 (0.258) | Table 3, p. 31 |
| What other institutions held | It did not go more with the news. On average it may have risen: 1.241 (0.678) | Table 3, p. 31 |
| Looking up reports on the firms | Rose by 11.4 per cent, mostly from places near hedge funds | pp. 18-19 |

## Why

The frozen words ask for errors that shrink "when the value becomes easier to know, with no change in who can act", and the entry takes the reverse too, a value that becomes harder to know.

*Is the coming of others a change in who can act?* No. No rule and no door changed; the same funds could act before. They acted more because there was more to gain. The authors call it substitution (p. 24). This answer works against the finding: more correction should make the drift smaller, and on average it grew all the same. So it does not explain the finding away, and alone it would not bring the study down.

*What does bring it down.*
1. The condition is not shown. The study says nothing on whether trading or selling short became dearer after the loss. An analyst who goes may take buyers and sellers along. Dearer trading would give the same slower answer, and that is the second account.
2. Half of the study speaks for the second account. Where bets on a fall had grown most, the added drift is gone (0.303 less 0.305; p 0.984; Table 9, p. 42). The same holds where hedge funds had bought most (0.384 less 0.598; p 0.149; Table 6, p. 36). So a value that is harder to know leaves no clear added error where somebody acts. That is a weak sign, as the holdings were not changed from outside.
3. The two groups were not alike before. In the two days after the news, firms that were to lose an analyst drifted hardly at all with the surprise (0.036, ours), and the firms compared with them drifted much (0.245). Afterwards the figures were 0.123 and 0.095 (ours; all from Table 2, p. 29). Of the 0.237, therefore, 0.150 is a fall among the firms that lost nobody, and 0.087 a rise among those that did. The authors do not discuss this. It may be in part a return to the usual.

*What still speaks for the first account,* and why I do not go down to "cannot tell":
- The loss came from outside: brokers closed their research for reasons of their own (pp. 2 and 7).
- Firms with six or more analysts showed no change: -0.017 (0.051; Table 7, p. 38). One fewer among many takes away little knowledge.
- With the price move on the day of the news in place of the surprise, the drift also rose, by 0.092 (0.038; Table 8, p. 40). There most of it, 0.066 (ours), is a rise among the firms that lost an analyst. So point 3 weakens the study and does not empty it.

*Does it still separate from "not being able to act"?* Only in part: by the study's own words nothing made acting harder, but nothing shows that either. The field should be left out.

A reader could keep "in line with it", since our method allows this when the conditions are met in part. I take the verdict less kind to an account that lies near our own view, as was done for Ivkovic and others.

## Exact words

### `evidence.json`, 13.F1, the study

| Field | Old | New |
|---|---|---|
| `finding` | Prices then answered earnings news more slowly (0.24, standard error 0.06). Where many bet on a fall there was no such change. | Prices then answered earnings news more slowly than in firms that lost nobody (0.24, standard error 0.06). More than half of this gap came from a change in those other firms. Where bets on a fall had grown most there was no such change. |
| `where` | draft of 2017, Tables 2 and 9, pp. 29 and 42 | draft of 2017, Tables 2 and 9, pp. 29 and 42; the share of the other firms is worked out by us from Table 2 |
| `meets_conditions` | yes | partly |
| `verdict` | supports | mixed |
| `why` | A loss of knowledge from outside made errors larger. It also shows that those who can act may make up for it. | A loss of knowledge from outside went with slower prices. But the study does not say whether trading or betting on a fall became dearer too, the firms differed before, and where others acted no added error was left. |
| `separates_from` | ["Not being able to act"] | leave the field out |

`sample`, `read`, `known_before`, `open_address` and `in_table` stay.

### `evidence.json`, 13.F1, the whole

`verdict` stays "mixed".

`verdict_text`, old: "To know more seems to help. Prices answered news more slowly when firms lost an analyst by chance. Errors also shrank when company reports came onto the internet, but trading became cheaper at the same time. And to know is not enough:"
New: "To know more seems to help, but no study shows it cleanly. Prices answered news more slowly when firms lost an analyst by chance, but the study does not say whether trading became dearer too, and where others came in to act no added error was left. Errors also shrank when company reports came onto the internet, but trading became cheaper at the same time. And to know is not enough:"
The rest stays.

`verdict_short`, old: "Knowing more seems to help: errors grew where an analyst was lost by chance, and shrank when company reports went online, though trading became cheaper too. It is not enough: in the laboratory large errors stood although the value was written down."
New: "Knowing more seems to help: prices answered news more slowly where an analyst was lost, and errors shrank when company reports went online. Neither is a clean test. Nor is it enough: in the laboratory large errors stood although the value was written down."

### `section.tex`

The study is not named there. Nothing has to change: "So knowing seems to help, but this is no clean test" still holds.

### `page.md`, `table.tex`, `EVIDENCE.md`

`page.md` and `EVIDENCE.md` follow from the fields when the program writes them. The study is not in `table.tex`. In `page.md`, line 17, the counts "mixed 18" and "in line with it 5" become 19 and 4.

### `changes.json`, one entry more

`{"result": "13.F1", "study": "chenkellywu2020", "first": "supports", "now": "mixed", "ground": "conditions", "condition": "The frozen file asks for errors that shrink \"when the value becomes easier to know, with no change in who can act\". The study does not show whether trading or selling short became dearer when the analyst was lost, and where others acted no added error was left. Changed by a later reading, after the outcomes were known: the account lies near our own view, so doubt does not help it.", "where": "Tables 2, 6 and 9, pp. 29, 36 and 42; READ_CHEN.md"}`

### `markets/STUDIES.md`

No. 7, last line, old: "- Does not measure: whether short-sale capacity was unchanged; drift may partly be pay for risk."
New: "- Does not measure: trading costs, the cost of selling short or the amount sold short after the loss; drift may partly be pay for risk.
- The groups differed before (Table 2, p. 29, column 3; ours): drift with the surprise over two days 0.036 before and 0.123 after in firms that lost an analyst, 0.245 and 0.095 in the others. Of the 0.237, 0.150 is a fall among the others.
- Table 3, p. 31: hedge fund holdings before the news went more with it, 0.091 (0.039); their average level did not clearly change, 0.055 (0.258)."

In the short list, "chenkellywu2020 (errors rise when analysts are lost)" leaves the line "Know changes, act does not" and gets its own: "- Know changes, whether act does is not shown: chenkellywu2020 (prices slower when analysts are lost; no trading costs printed)."

## Other chapters

The study has no entry in `not-corrected` or `what-keeps-right`; nothing changes there. `rounds/early-news/SETTLED.md` says that the drift "grew clearly" in such firms. Against the compared firms that is right. A line could add that more than half of it is a change in those other firms.

## Beside it

1. "Knowing more seems to help" now rests on three mixed studies, each with a fault of its own. I would keep "seems to", as all three point the same way. If the third person finds this too much, "may help" is the milder word.
2. The sums for Chapter 13, accounts of others, by the present file: 2 against, 18 mixed, 25 cannot tell, 5 in line. They become 2, 19, 25 and 4. In `AFTER_V53.md`, over all chapters, 8 in line and 46 mixed become 7 and 47.
3. The record for 13.F1 in `ledger.jsonl` still says "in line with it 2, mixed 1", from before both changes. It needs a new record.
4. The printed article of 2020 was not read. It has another title and may show trading costs or a check of the groups before the loss. If an open copy turns up, points 1 and 3 above should be looked at again.
