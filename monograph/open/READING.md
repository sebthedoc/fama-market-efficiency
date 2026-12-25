# Second reading of Chapter 14, 25 December 2026

Read once by an AI (Claude Opus 5.6) that neither searched for this chapter nor wrote its predictions or verdicts, but was the second reader of Chapters 2, 3, 7, 10 and 11 and in part of 4 and 5. That is a reason to weigh point 3 with care. Cai, Cenedese, Porter and Smith, Huber and Liao were opened at the pages named, and the verdicts of all chapters were read. Nothing else in the folder was changed.

Outcome: the four verdicts "nothing to see" are right. The figures in the section are right. But one of the three studies does not show what the sentence before it says, and the paragraph on all chapters must be rewritten: it counts verdicts on accounts of others as "against us", leaves out several of our own failures, and says "both ways" where the changes went mostly one way.

## Serious

### 1. The counts: use `own_` for us, `others_` apart, and mark results and not chapters
- The paragraph says "64 against us". That number holds verdicts on accounts of others. It is wrong in the direction less kind to us, and it is still wrong.
- `counts.json` was written before Chapter 13 got its mark. By the `evidence.json` files as they stood when I counted, ours are 62 results (`own_`, not 71) and accounts of others 24 (not 15). `evidence.py write` must run again before `fill_counts.py`.
- The mark stands on whole chapters, and two results are on the wrong side:
  - **13.D, the same mistakes everywhere, is ours.** Its own text says "We added this account, and it is not counted among the answers of the field". It speaks against us, and so do four of its 14 studies. With the mark on the chapter one of our failures is booked as a failure of others. This is the kind of error that must not stand.
  - **2.B, what the buyer expected, is an account of others**, with nine studies that cannot tell. This one is harmless, but it swells our "cannot tell".
  - Repair: let a result carry `"accounts_of_others": true` or `false`, which goes before the mark of the chapter. 13.D gets `false`, 2.B gets `true`.
- 9.F2 is the only result "in line", and it is an account of others. So `own_results_by_verdict.supports` is 0, and the sentence "Of our own results we found none that the studies, taken together, clearly bear out" is right. It should come first, not at the end.

### 2. The first thing learnt is too kind and leaves out what failed
- **"The theorems are not refuted by this, for their conditions were not met"** is right for the theorems (4.B, 7.B). It stands behind a list that also holds things that are no theorems: what we expected of real markets (8.C, 8.E), and our own prediction for American price steps (7.G), which failed by the rule that we had written down. For those no unmet condition may be pleaded. Say it apart.
- **7.G is not mentioned.** It is the only prediction with numbers that we wrote down and could look up, and it must be named.
- Also missing: that losers leave and take the pay of correction with them (6.E, against the use of it, one study); who pays and who earns (10.D); that evidence decides how fast people learn (11.D); that the same mistakes are made everywhere (13.D).
- **"Markets that we found came back when what had disturbed them was taken away"** is too sweeping. 8.F is now "cannot tell": it rests on one ban of three weeks, whose end was known. Write "After a short ban short sellers came back within weeks, which leans against us."
- "Published half-lives do change with what correctors are free to do" is right (8.E). Whether they change with correctors' money nobody has tested, and that is what our result is about. Add it.
- "neither the size of a shared mistake nor lasting uninformed trading should move the error, and in several studies they seem to" is right (4.B, 7.B), and fair.

### 3. "Some because they were too kind to us and some because they were too hard" is not the whole truth
From the lists at the ends of the readings: of the verdicts on *whole results* that a second reading changed, I found seven, and every one became milder. 5.B, 7.E, 7.F, 8.F and 12.B were "speaks against"; 3.B and 12.D were "mixed". Now 5.B and 7.E are "mixed" and the others "cannot tell". None became harder. Among single studies the changes went both ways (harder for instance Mitchell and others in 3.A, Shkilko in 10, Engelberg and others and Sonnemann in Chapter 4, Haruvy and Noussair in 5), but most were milder there too.
There is a reason: the first judge was told to take the less kind of two verdicts, and often went on where a condition was not met. But readers must be told, since writer and reader are the same model and both work for this monograph. Let the program count it (first verdict and new one, by result) and do not write a number by hand.

### 4. Cai and others does not measure what the sentence says
"Both have been measured, and mostly prices came no nearer to the value." In Cai the tax fell on *shares*, whose value is not known. The *warrants*, whose value was nearly nothing, were not taxed. So the study shows that a tax on one market can drive a price in another away from its value. It does not show what a tax does to the distance in the market that is taxed. The figure is right (p. 2: 2.4 yuan on average for five put warrants, from 1.16 before, p. 9), and "almost surely worthless" is fair ("virtually no fundamental values"). It compares 20 days before and after, without a market left untouched beside it, and the shares themselves did cool a little (p. 2), which we leave out.

### 5. Cenedese and others: the limit did not become stricter, the count did
P. 4 (file page 6): 24 basis points, British banks against others, from January 2016. Right. But what changed is how banks had to *report*: at the end of every month and averaged, and no longer at the end of the quarter alone, so that they could tidy their books less. The authors say that this "effectively made the leverage ratio more binding". And it is what these banks' own clients paid, not the gap of the whole market.

### Replacement for the paragraph "What has turned out wrong in this chapter", first part
"\emph{What has turned out wrong in this chapter.} Two sentences were too strong. We had written that nobody seemed to have measured what a tax on trades or a rule on borrowing does to the distance from a value that is fixed outside the market. Parts of it have been measured, and mostly prices came no nearer to the value. In 2016 British banks had to report their borrowing in a way that left them less room to make it look small. The gap that their clients paid in currency trades, which should be zero, grew by 0.24 points a year against that at other banks \known{\citealp[p.~4]{cenedese2021}, working paper of 2019}. A tax can also push an error elsewhere. When China raised its tax on trades in shares in 2007, trading in shares cooled a little, and warrants that were almost surely worthless, and were not taxed, rose by 2.4 yuan on average \known{\citealp[p.~2]{caihejiangxiong2021}, author version; the 20 days before and after}. In a laboratory a small tax left the distance from a known value as it was in three designs of four. In the fourth it became smaller, which the authors put down mostly to one market that had been far off without the tax \known{\citealp[pp.~16 and~32]{huberetal2017}, discussion paper}. None of the three counts what the rule itself costs, which was a part of our question."

## Checked and right

6. **Huber and others.** Table 5, p. 32: the fourth design (a tax by home market) -0.030 on 0.098, clear at 1 per cent; the other three not clear. The clause about the one market is on p. 16 and must be there, because without it the study looks kinder to such a tax than its authors are. It is against us in 12.E only in this weak sense.
7. **Porter and Smith 2003, p. 9.** "Prediction errors ranging from 1 to 20%" for the tops of nine experiments, with two numbers fitted on one. Right, and so are our three limits. Add a fourth: the rule is given the opening price of each market, so it is no forecast made before the market opens. They report Porter and Smith 1989 and Caginalp and Balenovich 1993, which were not read; we say "who report earlier work", good.
8. **Liao and others.** 583,859 accounts, 2005 to 2016 (p. 20); the longer an account had been open, the more its trading grew from 2014 to the top in May 2015 (Table 5, p. 50: 2.69 to 3.25, clear). Right. Say "with other things held fixed".
9. **The seven questions stay open as far as found.** Fair, also the sentence "That is less than saying that there is none".
10. **The second and third thing learnt** are fair. To the second add half a sentence: that older accounts do better there is a judgment on the same few studies, and no study sets them against ours. "Weightier than we had thought" can stay.
11. The page (`lead`, `verdict_text` of 14.A, `verdict_short`) says "where the value is known" of all three. Change to "parts of what a tax on trades or a limit on borrowing does have been measured".

## Replacement for the paragraphs on all chapters

The names in `\evn` exist in `counts.json` already. The numbers are to be filled by the program; I leave 0 in all places so that a forgotten run is seen.

"\emph{What the comparison of all chapters has shown.} \evn{chapters}{0} chapters were compared, with \evn{different_studies}{0} different studies. Two kinds of statements were held against them, and they must not be added up: results of ours, and accounts of others that Chapters~2, 9 and~13 put in order.

Of our own \evn{own_results}{0} results we found none that the studies, taken together, clearly bear out. They speak against \evn{own_results_by_verdict.speaks against}{0}, are mixed on \evn{own_results_by_verdict.mixed}{0} and cannot tell on \evn{own_results_by_verdict.cannot tell}{0}. For \evn{own_results_by_verdict.no study found}{0} we found no study, and \evn{own_results_by_verdict.nothing to see}{0} say nothing that could be observed. Behind this stand \evn{own_studies}{0} verdicts on single studies, where a study that bears on two results is counted for each: \evn{own_studies_by_verdict.speaks against}{0} against us, \evn{own_studies_by_verdict.mixed}{0} mixed, \evn{own_studies_by_verdict.supports}{0} in line, and \evn{own_studies_by_verdict.cannot tell}{0} that cannot tell.

The accounts of others do not come through whole either. Of \evn{others_results}{0}, studies speak against \evn{others_results_by_verdict.speaks against}{0}, are mixed on \evn{others_results_by_verdict.mixed}{0} and are in line with \evn{others_results_by_verdict.supports}{0}. This is no comparison between them and us: they were asked other questions, and we chose which of them to judge.

These counts are no measure of truth. They depend on what we found, and one good study can weigh more than ten.

Four things can be learnt from them. The first is that much of what we expected of real markets does badly. Large gaps do not lose the same number of points a year, and published half-lives do change with what correctors are free to do (Chapter~8); whether they change with correctors' money nobody has tested. The one prediction with numbers that we had written down beforehand and could look up, for American price steps, failed by our own rule (Chapter~7). Losers did not leave where we could see them (Chapter~6), and mistakes are not the same in all markets (Chapter~13). For these we can plead no unmet condition. With two theorems it is otherwise. In our models with free entry, neither the size of a shared mistake nor lasting uninformed trading should move the error, and in several studies they seem to (Chapters~4 and~7). Correctors were not free to enter there, or not shown to be, so the theorems are not refuted. But whoever uses them for a real market now has the burden of showing that they fit."

The second and third paragraphs can stay, with the addition of point 10. The fourth:

"The fourth is about the comparison itself. The first judge had to take the less kind of two verdicts. A second reader, who had not searched, then changed a number of them. For single studies the changes went both ways. For whole results nearly all of them made the verdict milder, mostly because a condition was not met, and a reader should know that. The first verdict and the reason are told wherever the verdict on a result changed. All of this was done by AI, by several instances of the same model, and no human referee has checked it."

If the program cannot count the changes, "nearly all" should be compared once more with the lists before the edition; I found no change to a harder verdict on a whole result.

## The notes for the owner

1. The sentence quoted from Section 14.8 no longer stands there. The present text says that few of these studies ask whether a rule brings a price nearer to its value, "and what they find does not settle it". That is right. Cai, Cenedese and Huber should be named there. "We had written" in the section then refers to an earlier edition; say which.
2. Right, and still open: `4-size.tex`, line 17, "found none", needs "in a real market" and the laboratory rule.
3. Right. The present text says "found none; it was one search". Add the accounts of Liao and others there.
4. Not checked (Hommes 2005 was not opened).
5. Not checked.

## List

| Study or result | First verdict | New verdict | Reason |
|---|---|---|---|
| 14.A to 14.D | nothing to see | the same | about what is in print, a proof, a plan, records |
| 13.D, for the count only | counted with others | counted as ours | we added the account |
| 2.B, for the count only | counted as ours | counted with others | its frozen page says so |

Not opened: Hommes 2005, the two articles of Caginalp and others, the printed versions of Cai, Cenedese, Huber and Liao, and the other nearest studies in `STUDIES.md`. The changes in the other chapters were taken from the lists in their readings, and some of these were being put in while I read.

<!-- first and new verdicts, made by evidence.py from changes.json -->
## First verdict, new verdict and what decided

The second reading changed no verdict.

<!-- end of the list made by evidence.py -->

## What was changed after this reading, 25 December 2026

All points were put in, by the one who wrote the section. No verdict changed. The two replacement texts were taken over, with these differences, because the chapters had moved on:

- 8.F is "speaks against" again. It is named among what does badly, as no refutation, since the result says what can happen.
- "For these we can plead no unmet condition" was not taken over. The verdicts on 8.E and 7.G say themselves that conditions were not met or that episodes were too few. The text now says that this is a weak excuse for them.
- 6.E is said of one study, 8.C as weak for some kinds of gaps. 10.D and 11.D are named.
- The number of accounts of others in line is given as a number only, so the sentence holds whatever it is. It is now 0.
- The fourth thing learnt gives the counted changes of the program instead of "nearly all", and what the opponent of another make found, with the statement that this is no confirmation.
- Cai p. 2 and Cenedese p. 4 were looked up again, and pp. 16 and 32 of Huber and others were opened now: they say what this reading says.
- Nobody has read the changed sentences a second time.

## Last look

Read on 25 December 2026 by the AI (Claude Opus 5.6) that made the second reading, so this is no fresh pair of eyes: only the changed lines, against the evidence.json files of the other chapters as they stand now. No study was opened again. The numbers in the \evn places were not checked. Nothing but this part was written.

Outcome: no verdict changes. The part on Cai, Cenedese, Huber and Porter and Smith is right, and so are page, lead and short verdict. In the paragraphs on all chapters two sentences are wrong (6.E, 11.D), one says too much of our second reading, and several need a limit or a word.

### 1. "A weak excuse": right in substance, better said plainly

The writer was right not to take over my "for these we can plead no unmet condition". It was wrong: 8.E names three conditions that are not met, 10.D says that its market was not observed, and 7.G failed in part because too few episodes could be read.
But "these are no theorems" is not true of all of them either. 6.E and 10.D rest on results that are proved in a model, and a part of 8.E is proved. What fails is not the proof but the expectation that markets look like the model. Say that, and leave out the word "excuse", which judges where a plain statement does.

### 2. 6.E: "Losers did not leave" is wrong

The finding in Chapter 6 says that more than three quarters of the day traders gave up within two years, but others came, so that the group kept its share of all trading. Of the practised ones who had lost, 95 of 100 went on. Section 14.8 of this chapter says itself that losers stop more often than winners. What stayed is the group and not each loser.

### 3. 11.D: how much, and not how fast

Falck and others and McLean and Pontiff measure how much of its gain a rule loses after it is published. Neither measures speed. Chapter 11 says "how much" and calls the two studies no clean tests.

### 4. The others

- **8.C:** true. Add "in what we found".
- **8.E:** true, but it rests on one study, of controls on capital, and "nobody has tested" should be "no study that we found tells".
- **7.G:** true, but the reader does not learn what happened, nor that the figure is only just two standard errors from zero. "On three episodes" hides that three were too few by the rule itself. And the prediction was about any rise in the cost of correcting; the American price steps were one episode.
- **10.D:** true.
- **13.D:** what differs is the habit of carrying the last change forward, between kinds of people and between things traded. "Mistakes are not the same" is wider than the evidence. The account was added by us, which should be said here.
- **8.F:** true. But the verdict is "speaks against" and not "leans". And it should say that in neither market those who pay for correction were shown to have left, which is the case we speak of.
- **6.C is missing.** It is the only one of our eleven results with "speaks against" that is not named. It is weak, and it belongs in the list for that reason too.
- **The theorems (4.B, 7.B):** true. Two findings against us are left out: gaps also moved with the money of hedge funds, which should not count either, and gaps between shares and options were smaller where the value swings more, the opposite of what we expect.
- "Of our own results we found none that the studies, taken together, clearly bear out": still true.

### 5. The second reading "went through" too much

Not every study was opened by a second reader. The readings list what was not opened, mostly studies that cannot tell. The sentence must say so. The count of three put back is right: Barardehi and others and the whole of 8.F, and Gao and Huang. "By instances of one model" is right.

### Replacements

The paragraph on the first thing learnt, from "The first is that" to its end:

"The first is that much of what we expected of real markets does badly. In what we found, large gaps do not lose the same number of points a year, though for some kinds of gaps the evidence is weak. Where the law kept correctors out, published half-lives were several times as long, by one study, so they do change with what correctors are free to do; whether they change with correctors' money no study that we found tells (both Chapter~8). We had written down with numbers how prices should answer when correcting becomes dearer. By our own rule this failed: where trading in small American firms became dearer, prices moved less at earnings news and not more, though only just beyond chance, and we could read three episodes where the rule asked for four (Chapter~7). Day traders in Taiwan lost every year, and as a group they kept their share of all trading: many gave up, and others came (Chapter~6). Investors have spent more on trying to beat the market than there was to gain, by one estimate, and some very fast traders have kept more than they spent (Chapter~10). How much of its gain a published rule loses has little to do with how strong the evidence on it was, in two studies that are no clean tests (Chapter~11). An account that we added, the same mistakes everywhere, does not hold: people carry the last change forward in some markets and expect the opposite in others (Chapter~13). Weakest is the evidence on separate errors, which were not smaller where there were more shares to choose from, in a test that its authors later left out (Chapter~6). In several of these cases a condition of ours was not met. That protects what is proved in a model. It does not protect the expectation that real markets look like the model, and that is what did badly. One more finding speaks against the use of a result and does not refute it. We say that a market can stay without correction after the cause has passed. In both markets that we found the correctors were back within weeks, though in neither had those who pay for correction been shown to leave (Chapter~8)."

The first sentences on the theorems:

"With two theorems it is otherwise. In our models with free entry, neither the size of a shared mistake, nor lasting uninformed trading, nor the money of correctors should move the error, and in several studies they seem to. Gaps between shares and options were also smaller where the value swings more, the opposite of what we expect (Chapters~4 and~7)."

The rest of that paragraph stays.

In the fourth thing learnt, in place of the sentence that begins "A second reader, who had not searched": "A second reader, who had not searched, then read the verdicts on our own results and on the studies for them, \evn{second_reading.verdicts}{446} in all, and opened most of the studies in the tables, but not every study. Of these verdicts \evn{second_reading.changed}{45} were changed: \evn{second_reading.by_direction.kinder}{41} became kinder to us and \evn{second_reading.by_direction.less kind}{4} less kind."

In the paragraph on accounts of others, if the number in line stays 0, "The number that they are in line with is 0" reads better as "They are clearly in line with none"; the program then has no place to fill, so this must be looked at once more if a verdict changes.

In NOTES.md the list of sentences that depend on other chapters should add 6.C.

## After the last look, 25 December 2026

All replacements are in, in the wording of the last look, and 6.C is in the list in NOTES.md. "They are clearly in line with none" replaces the number 0. The places for counts were filled again by the program. No verdict changed.
