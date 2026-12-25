# Chapter 3: second reading of the verdicts

Read on 25 December 2026 by an AI (Claude Opus 5.6) that did not search and did not write the predictions. "p." is the printed page. Read once; after a repair only the changed part is read again.

Opened at the place named: Ahern; Akey, Gregoire and Martineau; Aktas; Almgren; Ambrose; Back; Ben-Rephael; Benos and Jochec; Bucci; Collin-Dufresne and Fos; de Jong; Diercks; Duarte; Eaton; Ellul; Engelberg; Hendershott and Menkveld; Kacperczyk and Pagnotta; Lock; Malkiel and Xu; Mei; Mitchell, Pedersen and Pulvino; Mitchell, Pulvino and Stafford; Patro; Rappoport and Tuzun; Sato and Kanazawa; Scruggs; Summers; Tetlock. Opened, but the printed figure not found by my search of the text: Kampakis (0.0771), Gurkaynak and Wolfers (0.87). Only the head of the table: Hong and Susmel. Not opened: Poterba and Summers; eq. 73 of Kyle and Obizhaeva; those marked "abstract" (Shynkevich, Easley 2008, Choi).

Outcome: nothing refutes a result. The figures are nearly all right. What needs repair is what they are held to show. In 3.C and 3.B we count as "speaks against" studies that measure something else than our result (1, 2). In 3.A one study should count harder (3). Two findings that point the other way in 3.C are left out (1).

## Serious

1. **3.C: the push of one order is not "what price and orders have in common". The sentence "these are too low" is not shown.**
   Our result (Section 3.6.3) is about the common movement of price and orders. That is the push of an order *times* how much the orders vary. The studies print the push alone. When the informed wait for busy days, the push falls and the variation of orders rises, and the product can go either way.
   - Collin-Dufresne and Fos print enough to see it. Push 12.35 against 16.85 (Table 8, p. 47), a factor of 0.73. Turnover on the same days 2.18 per cent of the shares against 0.85 (Table 5, panel B, p. 44), a factor of 2.6. If the net orders vary about as total trading does, the common movement is higher on those days and not lower (our arithmetic; the spread of net orders is not printed). The return on those days was also higher, 0.62 per cent against -0.04 (same table).
   - Kacperczyk and Pagnotta: the same objection. The push is a coefficient for each order, and no common movement is printed.
   - So these two do not reach our result. They speak against the *usual use* of the push as a sign of informed people. That is worth telling, and it is unwelcome to anybody who reads orders that way, but it is no reading "far from the known earnings", which is what was frozen.
   - Verdict of both: "cannot tell". why, first sentence: "The push of one order fell on the days of the informed, so it is a bad sign of them. Our result is about the push times the variation of orders, and that is not printed; trading was 2.6 times as heavy on those days."
   - To the lead's question whether "mixed" is too kind for 3.C: no. It should stay "mixed", but for part (iii), what happens after the news (Tetlock against, Duarte both ways). On part (i) the answer is "cannot tell".
   **Left out, and pointing the other way:**
   - Shkilko 2019 (STUDIES.md, B2, there without the author's name; it is the study that Chapter 10 uses): on days when company insiders traded, the push of an order was 6 per cent above its mean, and 9 per cent for orders that took what was on offer (Table III, p. 38, both at the 1 per cent level). Our text says "mostly no higher, or even lower". Put it in; verdict "cannot tell" for the same reason as above.
   - Kadan and Manela 2026 (preprint, arXiv 2605.11180): the only study that uses *our* reading, price changes times orders. It is higher where a measure trained on trades of people known to be informed is higher (0.22 to 0.56 of a standard deviation for one; Table 4, p. 29; it explains 1 to 10 per cent within shares and days). It is also higher when small investors pay attention (pp. 28-29), which is as our warning says, and 3.57 times as high on days of earnings reports (p. 26, file p. 27). Verdict "cannot tell": both expect it, no earnings are set beside it. It has to be in the table, since the chapter leans on this paper elsewhere.
   - Text to replace in evidence.json (verdict_text): "Nobody has set the reading beside what the informed earned. The push of one order, which many use as a sign of informed people, was lower or no higher on their days in court cases and among buyers of large stakes, and a little higher among company insiders in Toronto. After public news some measures stay high and others fall."
   - lead and page: replace "Readings of secret knowledge from prices and orders were mostly no higher, or even lower, when people known to be informed traded" by "The push of an order, which is often read as a sign of secret knowledge, was in most studies no higher when people known to be informed traded; our own reading, which also counts how much the orders vary, was not tested."
   - section.tex: the heading sentence "Readings from prices and orders fail where they can be checked" becomes "The usual signs of the informed do badly where they can be checked". Strike "In these cases it is too low, because the informed choose their day, and of that our section says nothing." Write: "These studies measure how far one order pushes the price. Our reading takes that push together with how much the orders vary, and on the busy days that the informed choose the two go opposite ways. So the studies do not tell whether our reading would have been too low."

2. **3.B: the powers 0.60 and 0.49 are against the assumption, and not against the floor.**
   The floor is a sum that follows if the cost grows with the square. The studies show that for large orders it does not. By METHOD.md that is "the conditions are not met", and so "cannot tell". What was frozen as speaking against was a miss below the floor, and it was frozen too that no other verdict than "cannot tell" was expected.
   - Almgren and Sato: "cannot tell". Bucci: "cannot tell" (its first part meets the condition, for small orders). In "why" first: "Unwelcome: it takes away the condition of the floor for large orders."
   - Result 3.B: "cannot tell". verdict_text: "The upper limit is arithmetic and stands. The floor has not been tested by anybody that we found. Its condition fails for large orders, whose cost grows more slowly than with the square, so the floor in per cent that this chapter works out (Section 3.6.2) should not be used as an estimate."
   - This is not kinder in substance. The sentence that the number is not to be used must stay, in the lead too. If the owner of the chapter keeps "0.08 to 0.19 per cent" in Section 3.6.2, the same warning belongs there.
   - For the owner of the theorem, not for the text: with a cost that grows with a power p of the order the same argument seems to give a floor for the mean of the error to the power p/(p-1), which is 3 for p = 1.5 (my arithmetic, not checked by anybody). So the floor would change its form and not vanish.
   - Almgren: the power is that of the *speed* of trading, as the finding says; the section says "Measured on large orders it grows with a power of 0.60", which should be "with the speed of trading to the power 0.60". The lasting part has the power 0.89, give or take 0.10 (p. 20).

3. **3.A, Mitchell, Pulvino and Stafford 2002: too kind. Change to "speaks against" for the second half of (iii).**
   We had written that a record of many independent bets stands clear of chance. In five of six versions it does not (Table V, p. 572). We then take back half with "the uncorrected record does, by our sum" for "the main version". That is the version with buy at 1.25 and sell at 1.0 under the first rule (Table VI, p. 575): the best of the six, and the only one that also passes after the correction. The authors do not call it the main one.
   - finding, last sentence: "Without the correction the best of the six versions earned 22.0 per cent a year with swings of 24.8."
   - why: "We had expected that a record of many bets stands clear of chance, and mostly it does not. Only few bets ran at the same time, and many gaps never closed. No single bet is tested."
   - verdict: "speaks against". The result 3.A stays "mixed".
   - It speaks against the use of our sum (some 15 bets are enough) for real gaps, not against the theorem, whose errors all close at a known speed. Say that.

## 3.A: the other studies

4. **Lock 2007: "mixed" is right, but the best argument on our side and one on the other are missing.** The figures are right (37 and 7 of 86; Table 2, summary, p. 10 of the file).
   - The failures are of the *wrong sign* for our error. The ratios are above one and grow with the horizon (the index of B shares in Shanghai 1.13, 1.23, 1.46, 1.67 at 2, 4, 8, 16 weeks, Table 1, p. 5 of the file). That is prices that go on in one direction. An error that fades gives ratios below one. So the test has found something else than the fading of the gap. This is stronger than "a drift over weeks and not a slow return"; say it in these words.
   - Against us: the author gives thin trading only as a suggestion of others (p. 11 of the file). "few B shares were traded" is not in the study as a finding; write "the B market was much smaller".
   - The share counts as failing if one of four tests fails, so chance alone gives more than 5 per cent. "which is near the rate of false alarms" is right.
   - The 420 per cent are from 1993 to 2000 and the tests from 1992 to 2007. From 2001 residents could buy B shares and the gap shrank. Say it.
5. **Malkiel and Xu 2005: "cannot tell", not "mixed".** The frozen page says that a pattern in "many shares put together does not speak against it: ... not a test on one thing". This is an average of 59 funds, and for single funds nothing is printed. That the gap is plain beside the outside value everybody expects. The figures are right (22.59, 4.53, 98.04, 8.42; Table 1, p. 37). As for Lock, the sign is wrong for a fading error (+0.23), and from the third week on it is gone (p. 18). Keep it in the table, as unwelcome.
6. **Scruggs 2007: we tell less of the contrary than STUDIES.md has.** By the rough mark of two standard errors, not two but nine of the sixteen daily and weekly figures of single shares lie outside (our arithmetic: daily 0.037, 0.053, 0.058 and -0.070; weekly -0.117, -0.131, -0.073, -0.082, -0.102; marks 0.033 and 0.072). The author says of the daily ones that "most are not significantly different than zero" (p. 13), and his errors may be larger than ours. All are small.
   - finding: "... (correlation 0.01 to 0.06 in Amsterdam and London, -0.07 to 0.01 in New York) ... In weekly returns Royal Dutch and Shell show something in both cities (-0.08 to -0.13)."
   - why: replace "the weekly figures of two shares lie outside chance, by our sum" by "about half of the figures of single shares lie a little outside chance, by our rough sum".
   - section.tex: "In weekly returns, however, two of the single shares do stand out" becomes "By a rough count of ours, however, about half of these small figures for single shares lie outside chance."
   - "mixed" stays. The field separates_from (Fama) should be struck: it is for "supports".
7. de Jong 2009: right (0.718 a month, 8.6 per cent, 30.7; Table VI, p. 510; my own sum gives 1.8 too). "mark a" is 1 per cent. Good that we say it.
8. Shynkevich: rightly shown as unwelcome. But the second half of the lead sentence of the section, "Returns do not hide everything", should name it: it is the plainest contrary case, though only an abstract. One clause.
9. Summers quoting Schaefer: right, p. 599. The chapter had this quotation itself (Section 3.5.2), so "known_before" is "yes" and not "no".

## 3.C: smaller

10. Kacperczyk and Pagnotta 2019, draft of 2016: **do not print the mean gain of 831 thousand dollars.** In the same row (Table 4, panel G, p. 48) the least is 8.5, the largest 12,500 and the standard deviation 4,151. With that mean and range it can be at most 3,098 (our arithmetic). One of the figures is wrong and we do not know which. Print the median, 94 thousand. Both in evidence.json and in section.tex.
    Also: without firm effects the push was *lower* on these days (-0.007, standard error 0.003, panel A, p. 49). We print only the weaker line (-0.003). Say "lower, or no higher".
    Chapter 10 uses the draft of 2017 of the same study with other samples (453 cases). Name the draft in both places.
11. Ahern: "no measure that the author tried showed their days" follows the summary. But Table VIII, p. 53, has the autocorrelation of orders higher on insider days when they had time (0.075, p = 0.008), and Chapter 10 prints just that. The two chapters contradict each other. Write here: "none of the usual measures showed their days".
12. Akey: the figures are right (0.0080 and 0.0312, Table 6, p. 51). "0.8 per cent, standard error 1" needs its unit: "of its usual variation". Volume was higher as well.
13. Tetlock: right (p. 34). In the section "a little less after news than before, 1.60 against 1.66 two days away" is right too. "speaks against" can stand; it is small, and gone after ten days.
14. Duarte: right (pp. 18, 27). A third measure of the study, from orders alone too, *fell* from 51 to 46 per cent on the day of the report (p. 27). So "the common measure from orders alone" is one of two. Add it to "why": it weakens the half that is as predicted.
15. Back, Aktas, Benos, Eaton, Engelberg: right. Eaton: both figures are from Table 5, p. 45, and only the first from p. 4.
16. The well-known study that is missing from the text is Bogousslavsky, Fos and Muravyev (2024), which was seen in abstract only. It finds, by the abstract, a measure that does pick out informed trades. That is unwelcome under "would be seen if not". Put it in with "cannot tell", abstract only.

## 3.D: smaller; the verdict is right

17. Hendershott and Menkveld: the figures are on p. 406, not 405.
18. Patro: 0.373 and 0.160 are the spread over all funds and months together (Table II, p. 30). Lasting differences between funds are in it. So "the gap swings by" is wrong; write "the gaps of funds with foreign shares are spread by 0.37, those of the others by 0.16". That makes the comparison with the speed of closing weaker; say so in "why". The rest is right (13.5 and 13.9, p. 31).
19. Ben-Rephael: the link with the measure of fear is on p. 364, the 1.95 on p. 363, as the section has it.
20. Mitchell, Pedersen and Pulvino; Ambrose; Ellul; Rappoport: right. Ellul's 11 per cent is a median; say so.

## Can section.tex be read without finance?

Less easily than that of Chapter 10. The first subject is the hardest (pushes, stakes, court cases, all in one paragraph). Proposal: begin with 3.A, the main result of the chapter, and take prices and orders after it; the unwelcome is then still first within each subject. If the order is kept, these need a clause where they first stand:
- "the push of an order": say once "how far the price moves when somebody buys a given amount".
- "12.4 against 16.8 on the scale of the study": say "about a quarter less" and leave the figures to the table.
- "the lopsidedness of orders": "how far buying outweighs selling, or the other way".
- "random walk": "the test asks whether past returns say anything about the next".
- "closed-end funds": "funds whose own shares are traded and can be priced apart from what they hold".
- "corrected for risk, reached two standard errors": "stood clear of chance by the usual mark".
- "convertible bonds": "bonds that can be exchanged for shares".
- "The floor in per cent that we worked out from the costs of one large manager" : give it in brackets, 0.08 to 0.19 per cent, since a reader of this section alone does not know it.
- "power of 0.60", "in step": one line would help: "if a doubled order pushed the price twice as far, the power would be 1; with 0.5 it pushes it 1.4 times as far".

## Section and page against evidence.json

They agree in verdicts and figures. After the changes: speaks against 2 (Mitchell and others 2002, Tetlock); run the program for the rest. "No study passed that mark here, and several point the other way" stays true.

## What was done with this reading (25 December 2026, by the writer of the chapter)

All twenty points are in, the serious ones first. The pages behind the changes that are kind to us were opened by the writer: Collin-Dufresne and Fos, Tables 5 and 8; Kacperczyk and Pagnotta, Tables 4 and 5; Almgren, p. 20; Sato, p. 3; Bucci, p. 3; Malkiel and Xu, pp. 8, 18 and 37; Shkilko, Table III; Kadan and Manela, pp. 26 to 29. Table 5 of Collin-Dufresne and Fos, p. 18 of Malkiel and Xu, Shkilko and Kadan and Manela were opened for this; the others had been opened by the writer earlier the same day, and their text was compared again. They bear the reading out. On days of earnings reports Kadan and Manela print both parts: the push of an order falls and the variation of orders rises by more, so the two together rise (Table 3, p. 27). That is just what point 1 says can happen.

### Verdicts, first and new

| Study or result | First | New | Reason |
|---|---|---|---|
| 3.B, whole | mixed | cannot tell | the studies take away the condition of the floor and do not test it; that the figure is not to be used stays, in the lead too |
| 3.B, Almgren; Sato and Kanazawa | speaks against | cannot tell | as above |
| 3.B, Bucci | mixed | cannot tell | as above |
| 3.C, Collin-Dufresne and Fos; Kacperczyk and Pagnotta | speaks against | cannot tell | they print the push of one order, and our reading is the push times the variation of orders |
| 3.A, Mitchell, Pulvino and Stafford | mixed | speaks against | many bets together mostly did not stand clear of chance |
| 3.A, Malkiel and Xu | mixed | cannot tell | an average of many funds is not a test on one thing |
| 3.A, whole; 3.C, whole; 3.D, whole | mixed; mixed; cannot tell | unchanged | the grounds of 3.C are others now: what happens after the news |
| Shkilko; Kadan and Manela; Bogousslavsky and others (3.C) | not in | cannot tell | added |

### Where the less kind reading was taken

- (This point no longer holds: see the end of the last look.) Ahern, and Akey and others: the objection of point 1 holds for them too, since they print signs of the informed and not our reading. By it they would be "cannot tell". The reading did not ask for that, and "mixed" is less kind to us, so both stay "mixed".
- Tetlock prints the push alone as well, and by point 1 would be "cannot tell" for our own reading. The reading lets "speaks against" stand, and it stands: what was written down beforehand speaks of the usual measures after the news.

### Notes

- Kampakis and others, p. 8: the figure is printed as "0.077,10", which is why a search for 0.0771 finds nothing. Gurkaynak and Wolfers, Table 1, p. 8: printed as 0.868, rounded by us.
- The figure 3.57 of Kadan and Manela stands on p. 26 and again on p. 38 of the preprint. Chapter 10 names p. 38.
- Two points for the owner of the chapter are not in our files: the warning belongs beside "0.08 to 0.19 per cent" in Section 3.6.2 as well, and the idea of a floor for other powers (point 2) has not been checked by anybody.

## Changed after the second reading and not read again: only these need a look

1. evidence.json 3.C, new rows: Kadan and Manela (pp. 26-29, Tables 3 and 4), Shkilko (Table III, p. 38), Bogousslavsky and others (abstract). The turnover in the row of Collin-Dufresne and Fos (Table 5, p. 44).
2. evidence.json 3.C, verdict_text, and section.tex, the paragraphs on the usual signs of the informed and on what comes after public news. Easley and others is now named there too.
3. evidence.json 3.B, verdict and verdict_text, and section.tex, the paragraph on the floor.
4. evidence.json 3.A, Lock (sign of the failures, Table 1; years; the smaller B market, p. 11 of the file), Malkiel and Xu, Mitchell and others, Scruggs, and section.tex, the first two paragraphs. The order of the section is new: 3.A comes first.
5. evidence.json 3.C, Duarte (third measure, p. 27), Ahern, Akey, Kacperczyk and Pagnotta (median and no mean); 3.D, Patro, Ellul, Hendershott and Menkveld (p. 406).
6. The lead, `verdict_short` for each result, and which studies are in the table: 14 of 38 entries. All that speak against a result and all mixed ones are among them. Of the unwelcome ones that cannot tell, Shynkevich, Bucci, Kacperczyk and Pagnotta, Easley and others, Bogousslavsky and others and Ben-Rephael and others are named in section.tex.
7. After the verdicts and before this reading: evidence.json 3.D, STUDIES.md and sources.bib give Kyle and Obizhaeva credit for the rule (p. 35, equation 73).

## Last look

25 December 2026, an AI (Claude Opus 5.6). Only the changed lines, against the pages named. Not opened again: Mei and others, Poterba and Summers, Bogousslavsky and others beyond our quotation of the abstract, eq. 73 of Kyle and Obizhaeva, and the studies whose rows changed in wording only (Lock, Malkiel and Xu, Scruggs, Duarte, Patro, Ellul, Hendershott and Menkveld).

### The question: is it consistent that Ahern and Akey stay "mixed" and Tetlock "speaks against"?

For Tetlock yes, for Ahern and for Akey and others no.

The frozen text speaks of two different things. Part (i) is about our own reading, the push times how much the orders vary, held against what the informed earned. Parts (ii) and (iii) are about "the usual measures" and "such measures", when the public has news. What would speak against us is named for both: usual measures that find the informed reliably, "also where the uninformed trade on the news", or our reading far from the known earnings.

- Tetlock: `speaks against` stays. He measures the push, one of the usual measures, before and after public news. That is part (iii) by its words. We wrote that such measures rise also after the news; his is lower two days after (1.60 against 1.66, p. 34), and after ten days not clearly so. The objection about our own reading does not touch part (iii).
- Ahern: change to `cannot tell`. He asks whether the usual measures find people who hold a secret before the news is out. That is part (i), with no earnings and without our reading. It would refute us only if the measures found the informed also where others trade on news, and that he does not look at. It is the same case as Collin-Dufresne and Fos, and Kacperczyk and Pagnotta.
- Akey and others: change to `cannot tell`, for the same reason. The hackers traded before the reports were out.
- "The less kind reading" is no ground here. It decides between two verdicts that are both open, and by the rule that moved the other two studies `mixed` is not open. Nor is the change a gain for us: it takes away two rows that were half in our favour.
- 3.C as a whole stays `mixed`, on part (iii) alone: Tetlock against, Duarte and others both ways. Part (i): nobody has tested it.

New reasons. Ahern: "The usual signs fail where knowledge lasts and some of them work where it is short-lived. That is about the usual signs. Our own reading and what the insiders earned are not printed." Akey and others: "The cost of a trade rises a little and the lopsidedness of orders does not. Again these are the usual signs, before the news is out, and no earnings are set beside them."
In the note "Where the less kind reading was taken" the first point falls. Both rows may stay in the table.

### The changed lines

1. Mitchell, Pulvino and Stafford: right. t values 1.60, 2.17, 0.78, 0.06, 1.54, 0.61 (Table V, p. 572), one of six above two; "for the most part, statistically unreliable" (p. 574); 22.0 and 24.8 per cent (Table VI, p. 575). `speaks against` is right, and the reason names rightly what it speaks against.
2. Shkilko: right (0.06 and 0.09, Table III, p. 38; 111 firms; October 2004 to December 2006). Where insiders' orders waited to be taken, the figure is 0.00; add it.
3. Kadan and Manela: right. 3.57 is on p. 26, from the 1.27 of Table 3 on p. 27; 0.219 to 0.561 on p. 29. Three additions:
   - The 3.57 is the lowest of four versions (1.27 to 1.38, which is 3.6 to 4.0 times), and days on which the push came out below zero are left out (note to Table 3). Say "about 3.6 times or more".
   - The section does not tell this figure. It should: it is the only number there is on our reading and public news. On the days of the reports the push falls, as with Tetlock, and our reading rises. It is as we wrote in part (iii), and yet no support, since the authors read it as the worth of private knowledge about the report. One sentence in the paragraph on public news: "On days of earnings reports the push falls in a preprint too, but our reading, which also counts how much the orders vary, is more than three times as high \known{\citealp[pp.~26--27]{kadanmanela2026}, preprint}; its authors take that for the worth of private knowledge, so it does not tell."
   - "People known to be informed" includes short sellers, whom the authors count so. Write "people whom the authors take to be informed".
4. Bogousslavsky and others: the row agrees with the sentence that we quote from the abstract. `cannot tell` is right.
5. Kacperczyk and Pagnotta: the median is right (93.55 thousand, Table 4, panel G, p. 48), but it is not one of trades. The text (section on the data) speaks of "the profits reported by traders". Write "Half of the traders reported a gain of less than about 94 thousand dollars" for "Half of the trades gained less than 94 thousand dollars". The two pushes: -0.007 (0.003) checked in panel A, p. 49; the other as in the first reading.
6. 3.B, the new reasons: right. 0.600 give or take 0.038 and 0.891 give or take 0.10 stand in Almgren and others. `cannot tell` is right, and the unwelcome part, that the figure is not to be used, is still said in the verdict and in the section.
7. 3.C, the new reasons for Collin-Dufresne and Fos and for Kacperczyk and Pagnotta: right, and the same yardstick as above.
8. Ahern, finding: "the lopsidedness of orders did show them" leaves out the second sign that the abstract names, how far one order is followed by another of the same kind. Add it.
9. `verdict_text` of 3.B and of 3.C each end or contain a sentence on "a first reading" and "a second". That is our workshop and not evidence. Take both sentences out; the history stands in this file.

Nothing else in these lines needs a change.

### What was done with the last look (25 December 2026, by the writer of the chapter)

The pages behind the changes were opened once more and bear them out: Ahern, abstract; Akey and others, Table 6 and the text on it; Kadan and Manela, pp. 26 and 27; Kacperczyk and Pagnotta, pp. 28 and 48; Shkilko, p. 38. Points 1 to 8 and both changed verdicts are in, in the wording of the reader but for small joining words. Nothing was read again after that.

| Study or result | Before | New | Reason |
|---|---|---|---|
| 3.C, Ahern | mixed | cannot tell | the usual signs before the news is out; our own reading and the earnings are not printed |
| 3.C, Akey and others | mixed | cannot tell | the same |
| 3.C, Tetlock | speaks against | unchanged | it is about the usual measures after the news, as written down beforehand |
| 3.C, whole | mixed | unchanged | rests on what comes after public news alone |

Point 9 was decided otherwise by the lead: the sentence on the first verdict stays in `verdict_text` of 3.B, where the verdict on the result changed, now in one short sentence. It is out of 3.C, whose verdict did not change.

<!-- first and new verdicts, made by evidence.py from changes.json -->
## First verdict, new verdict and what decided

Made by the program from changes.json; "kinder" and "less kind" are meant towards the result or account.

| Result | Study | First verdict | New verdict | Direction | Condition that decided | Where |
|---|---|---|---|---|---|---|
| 3.B | the whole | mixed | cannot tell | kinder | a condition written down beforehand was not met: The floor was given for "a cost of an order that grows with its square", and the file says "we expect no verdict other than". The three studies measure how the cost grows and find that it grows more slowly for large orders. So the condition fails, and nobody compared a miss with a floor. The same file says that a miss below the floor would "show that costs do not grow with the square"; that part stays told as unwelcome. | Almgren and others, p. 20; Sato and Kanazawa, Figure 2, p. 3; Bucci and others, Figure 1, p. 3; READING.md, point 2 |
| 3.B | almgren2005 | speaks against | cannot tell | kinder | a condition written down beforehand was not met: The condition of the floor is "a cost of an order that grows with its square". Here the loss for each share grows with the speed of trading to the power 0.60 and not 1, so the condition is not met, and no miss is set beside a floor. | draft of May 2005, p. 20; READING.md, point 2 |
| 3.B | satokanazawa2025 | speaks against | cannot tell | kinder | a condition written down beforehand was not met: The condition of the floor is "a cost of an order that grows with its square". Here the push grows with the size of the order to the power 0.489 and not 1. The prediction is also for "markets that settle", and these are shares. | Figure 2, p. 3 of the arXiv copy; READING.md, point 2 |
| 3.B | bucci2019 | mixed | cannot tell | kinder | a condition written down beforehand was not met: The condition of the floor is "a cost of an order that grows with its square". Here it holds for very small orders and fails for larger ones, and no miss is set beside a floor. | Figure 1, p. 3 of the arXiv copy; READING.md, point 2 |
| 3.C | collindufresnefos2015 | speaks against | cannot tell | kinder | a condition written down beforehand was not met: The result is that "the common movement of price and orders gives the pay of the informed", and the prediction is that "the pay read from prices and orders is near what they earned". The study prints the push of one order alone. The common movement is the push times how much the orders vary, and that is not printed; trading was 2.6 times as heavy on the days of the informed. | draft of 2012, Table 8, p. 47, and Table 5, p. 44; READING.md, point 1 |
| 3.C | kacperczykpagnotta2019 | speaks against | cannot tell | kinder | a condition written down beforehand was not met: The prediction is that "the pay read from prices and orders is near what they earned". The study prints a push for each order and the gains, but not the push together with how much the orders vary, so our reading cannot be set beside the gains. | draft of 2016, Tables 4 and 5, pp. 48-49; READING.md, point 1 |
| 3.C | ahern2020 | mixed | cannot tell | kinder | a condition written down beforehand was not met: The prediction is that "the pay read from prices and orders is near what they earned"; neither our reading nor the earnings are printed. Against us would be "Measures from orders that find informed traders reliably, also where the uninformed trade on the news". The study looks at the usual measures before the news is out, and not at times when others trade on news. | draft of 2018, abstract and Tables V and VI, pp. 48-49; READING.md, last look, the question on Ahern and Akey |
| 3.C | akey2022 | mixed | cannot tell | kinder | a condition written down beforehand was not met: The prediction is that "the pay read from prices and orders is near what they earned"; no earnings are set beside the measures, and our reading is not printed. Against us would be "Measures from orders that find informed traders reliably, also where the uninformed trade on the news". The hackers traded before the reports were out, so that case is not looked at. | draft of 2021, Table 6, p. 51; READING.md, last look, the question on Ahern and Akey |
| 3.A | mitchell2002 | mixed | speaks against | less kind | the study says something else than we had written: We had written that the record of a single bet does not stand clear of chance, "while a record of many independent bets does". In five of six versions it does not. We had called the best of the six the main version, which the authors do not. | Table V, p. 572; p. 574; Table VI, p. 575; READING.md, point 3 |
| 3.A | malkielxu2005 | mixed | cannot tell | kinder | a condition written down beforehand was not met: The file says that a slow pattern in "the returns of a whole market or of many shares put together does not speak against it", since the second is "not a test on one thing". The study prints an average of 59 funds and nothing for single funds. | Table 1, p. 37, and p. 18; READING.md, point 5 |

<!-- end of the list made by evidence.py -->
