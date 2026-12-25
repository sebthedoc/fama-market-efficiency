# Ivkovic, Kim and Muravyev (2025) in Chapter 13, judged again

25 December 2026, by an AI (Claude Opus 5.6). I did not give the first verdict. I entered later changes for other studies in this chapter's files. No search was made. Copy read: version of 15 March 2025, pp. 1, 4, 5, 16, 17 and 22 to 26 and Tables 1 to 5 in full, the rest searched by words. Pages here are the printed ones; the file has one more.

## Verdict

*The study: from "in line with it" to "mixed".* *The whole result, 13.F1: "mixed", as before.* The study counts of 13.F1 become 1 in line, 2 mixed, 3 cannot tell. The second account, 13.F2, stays "mixed", but its text leans on the same study and has to change.

## Why

The frozen words ask for errors that shrink "when the value becomes easier to know, with no change in who can act", and say that only "a change from outside in one of the two" tells the accounts apart.

*What is not met.* For the shares in the rules that use accounts, two measures of how far trading moves the price fell when the reports went online (Table 5, p. 45): one by 0.54 against a mean of 4.96 (t -4.80), the other by 0.22 against 3.54 (t -10.36). The authors say the shares became "more liquid" (p. 24). So acting became cheaper as well as knowing, and the condition is met only in part.

*What we said without a source.* Our reason says that betting against the shares "was as hard as before". The study prints nothing on the cost of selling short. It prints only that fewer shares were sold short afterwards (-0.097 against a mean of 0.24, Table 5). The sentence must go wherever it stands.

*What still speaks for the first account,* and why I do not go down to "cannot tell":
- Rules that do not use accounts showed no clear change (-0.04 to -0.12, t -0.34 to -0.95; Table 2, p. 42). Cheaper trading alone should have moved them too. But the measures of trading are printed only for the shares in the rules that use accounts, so this is an argument and no proof.
- With size, book value and one of the two measures of trading held fixed, the difference hardly moves (-0.41 to -0.48 instead of -0.42 to -0.49; Table 2, Panel B).
- The fall came from firms with few analysts (-0.71, t -3.27) and not from those with many (0.03, t 0.17; Table 3, p. 43).

*Does it still separate from "not being able to act"?* Only in part, by the first two points. The field should be left out.

*What the authors credit.* They find their results closer to small investors "causing less mispricing" than to more correction (p. 25). This does not speak against the first account, which says that errors shrink when more is known, by whomever. It does speak against telling the study as a success of those who correct.

A reader could keep "in line with it", since our method allows this when the conditions are met in part. I take the verdict less kind to the account that lies nearer to our own view, as was settled for other studies of this chapter.

## Exact words

### `evidence.json`, 13.F1, the study

| Field | Old | New |
|---|---|---|
| `finding` | Rules that use company accounts came to earn 0.42 to 0.49 per cent a month less, against rules that do not use them (t -3.1 to -3.7). | Rules that use company accounts came to earn 0.42 to 0.49 per cent a month less, against rules that do not use them (t -3.1 to -3.7). The others showed no clear change. In the shares of the first kind trading became cheaper too, by two measures. |
| `where` | working paper, Table 2, p. 42 | working paper, Table 2, p. 42; Table 5, p. 45 |
| `meets_conditions` | yes | partly |
| `verdict` | supports | mixed |
| `why` | Knowing became cheaper, the rules on who may act stayed, and only the errors that the reports show became smaller. They shrank most in shares that one had to bet against, although that was as hard as before. | Knowing became cheaper, and only the errors that the reports show became clearly smaller. But acting became cheaper as well, so the two accounts are told apart only in part. The authors credit fewer mistakes by small investors more than more correction. |
| `separates_from` | ["Not being able to act"] | leave the field out |

### `evidence.json`, 13.F1, the whole

`verdict` stays "mixed".

`verdict_text`, old: "To know more helps. Errors shrank when company reports came onto the internet, and grew when firms lost an analyst by chance. But it is not enough:"
New: "To know more seems to help. Prices answered news more slowly when firms lost an analyst by chance. Errors also shrank when company reports came onto the internet, but trading became cheaper at the same time. And to know is not enough:"
The rest stays.

`verdict_short`, old: "Knowing more helps: errors shrank when company reports went online and grew where an analyst was lost by chance. It is not enough: in the laboratory large errors stood although the value was written down."
New: "Knowing more seems to help: errors grew where an analyst was lost by chance, and shrank when company reports went online, though trading became cheaper too. It is not enough: in the laboratory large errors stood although the value was written down."

### `evidence.json`, 13.F2, `verdict_text`

Old: "Against that, errors in real shares shrank when company reports went online, although betting against them was as hard as before."
New: "Errors in real shares also shrank when company reports went online, but trading in them became cheaper at the same time, so this does not tell the two accounts apart."

### `section.tex`, line 13

Old: "So knowing helps. But in the laboratory shares cost far too much although their value was written down,"
New: "The rules that do not use them showed no clear change. So knowing seems to help, but this is no clean test: trading in the same shares became cheaper too \known{\citealp[p.~45]{ivkovickimmuravyev2025}}. And in the laboratory shares cost far too much although their value was written down,"

Old, at the end of the paragraph: "The company reports speak against the strict form of this, in which knowing helps nobody who cannot act: errors shrank most in shares that one had to bet against, although that was as hard as before."
New: "The company reports do not settle it. Errors shrank most in shares that one had to bet against, but trading became cheaper at the same time, and the study does not say whether betting against them did."

### `page.md` and `table.tex`

Both are made by the program from the fields above. In `page.md`, line 11, the words after *Mixed.* become the new `verdict_short`. In `table.tex`, "In line with it:" becomes "Mixed:". If the table is full, this study may give way to one that is in line with an account.

### `changes.json`, one entry more

`{"result": "13.F1", "study": "ivkovickimmuravyev2025", "first": "supports", "now": "mixed", "ground": "conditions", "condition": "The frozen file asks for errors that shrink \"when the value becomes easier to know, with no change in who can act\". By two measures trading in the same shares became cheaper as well. Changed by a later reading, after the outcomes were known: the account lies near our own view, so doubt does not help it.", "where": "Table 5, p. 45; READ_IVKOVIC.md"}`

### `markets/STUDIES.md`, no. 8 and the short list

Old: "Public information cheaper, rules of who can act unchanged. The fall in the short legs says that the errors were ones that had to be sold against, so knowing helped although shorting was as hard as before: against "both are needed" in its strong form."
New: "Public information cheaper, but trading cheaper too (Table 5, p. 45: Kyle's lambda -0.54 against a mean of 4.96, Amihud -0.22 against 3.54). The fall is in the short legs. The cost of selling short is not printed, so the study does not speak against "both are needed"."
In the short list the study moves from "Know changes, act does not" to a line of its own: "Both change". Whether Hirshleifer and Ma belong there too cannot be seen from their abstract; they share the event.

### `what-keeps-right/STUDIES.md`, no. 6, after the line on Table 5

Add: "So trading in the same shares became cheaper when the reports went online, by two measures of how far trading moves the price; the fall in the gains can therefore not be put down to cheaper knowledge alone."

## Beside it

1. *Chen, Kelly and Wu is now the only study in line with 13.F1, and it has the same open question.* The frozen words ask that acting stays the same. Our own list says that the study does not show whether short selling was unchanged. In a search of the draft by words I found spreads between buying and selling prices used only to choose firms for comparison, and no figure for how trading costs moved after the loss. I have not judged it. If it went to "mixed" as well, 13.F1 would still be "mixed", but "seems to help" would rest on the laboratory and on studies that change both things.
2. The point in `READING.md` that the reports speak against "both are needed" (first reading, on this study) rested on the same sentence about short selling. A line under it should say that it no longer holds.
3. The sums for Chapter 13, accounts of others, by the present file: 2 against, 17 mixed, 25 cannot tell, 6 in line. They become 2, 18, 25 and 5.
