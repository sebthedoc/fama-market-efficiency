# Written before any search: does the spread of a crowd's answers tell how far the crowd as a whole is off?

Chapter 5, 25 December 2026. To be frozen by the Lead of the evidence. No search on this, for figures or for theory, before the fingerprint of this file is public.

## The idea

A mistake that many share stays in a price. How large it is cannot be seen beforehand, but how far people's answers lie apart can. If the two go together in a steady way, the spread that is seen beforehand gives the size of the shared mistake that has to be reckoned with. That would be a first input to the size of the mistake alone.

It is tested where the truth is known to somebody and comes out, so that surprise plays no part: people are asked for a quantity that has a true value on the day they are asked. There is no money and no price in this. It is a test of a way to measure and not of a theorem of ours. If it fails here, we do not carry it to prices. If it holds here, prices still need a test of their own.

## Words

- *Scale*: logarithms for quantities that can only be positive, plain points for shares and percentages.
- *Centre*: the mean of the answers on that scale, or their median if the mean is not printed.
- *Spread* D: the standard deviation of single answers on that scale; from printed quartiles, their distance divided by 1.35.
- *Shared error* S: the distance of the centre from the truth.
- *Ratio* R = S/D for one question.
- *Kind*: the questions of one sort in one study (counting things in a picture, distances, prices of goods, shares of a population, and so on), as the study sorts them.
- A question is usable if at least 100 people answered it on their own, without having seen the answers of others. A kind is usable if it has at least 5 usable questions.

## Predictions

**A. The shared part does not go away.** The median of R in a kind is at least 0.1. With 100 independent answers chance alone gives 0.07, and less with more.
- Holds: in at least three quarters of the usable kinds. Fails: in at most half. Otherwise undecided.
- At least four kinds from three studies are needed, here and in B.

**B. The ratio has a usual size.** The median of R in a kind lies between 0.1 and 0.6.
- Holds: in at least three quarters of the usable kinds. Fails: in at most half. Otherwise undecided.

**C. The tail is short.** Within a kind at least 90 per cent of the questions have an R below three times the median of that kind.
- Holds for a kind with at least 20 questions if it is so; fails there if it is less than 80 per cent.
- For the whole: holds if it holds in more than half of at least two such kinds and fails in none. Fails if it fails in at least half.

**D. More spread, more shared error.** Across the questions of one kind the rank correlation of S and D is at least 0.3.
- Holds for a kind with at least 10 questions: the figure is at least 0.3 and two standard errors above zero. Fails: the figure is below 0.3 by two standard errors, or it is negative. The standard error is taken as one over the root of the number of questions less one.
- For the whole: as in C.
- Counts only on a scale without units (logarithms, or points of a percentage). In plain units a question about large numbers has a large S and a large D for no other reason.

## Verdict

- *The spread can be used for a size:* B, C and D hold.
- *It cannot:* B, C or D fails.
- *Undecided:* everything else. *Not tested:* too few usable kinds for B, or none for D.
A alone is no success: that crowds share errors is expected by nearly everybody.

## Who expects something else

- The argument from number (independent mistakes): S goes to zero in a large crowd, whatever D is. Against A.
- Those who find that disagreement says little about uncertainty, in work on forecasts: no relation. Against D.
- The view that a crowd is most wrong when it agrees most: a negative relation. Against D.

## What could mislead, written down now

- Studies choose questions on which people are known to err, or on which crowds do well. Report how the questions were chosen.
- Where answers have a floor or a ceiling, S and D are tied together near it. A kind of shares of a population in which most true values lie below 5 or above 95 per cent is reported but not counted in D.
- A few wild answers make D large. If a study removes them by a rule, take its figures and say so.
- A mistake that all hold in the same strength adds nothing to the spread. Where that is the usual case, D must fail. So a failure would mean that a shared mistake cannot be seen in anything that people disagree about.

## Reported, not counted

Forecasts of things that are not yet settled (earnings, inflation, returns), since a common error there is partly surprise. Crowds in which people had seen others' answers. Answers with money at stake, set beside answers without it in the same study.

## What the writer knows

An AI (Claude Opus 5.6). No search was made on this question before this was written.
*Held in the project and used to choose the limits of B:* van Dolder and van den Assem 2018, three crowds, R of 0.12, 0.23 and 0.35 (`calibration.py`). They may not be counted.
*Held in the project:* Diebold, Mora and Shin 2026 (forecasters); Camerer 1987; Bazerman and Samuelson 1983 (mean guess 5.13 for 8 dollars); Levine and others 2014; Simoiu and others 2019, set aside by an earlier searcher without a figure for this. Everything else in the lists of `evidence/` on the day of the fingerprint.
*From memory, not opened:* Galton 1907 (crowd about one per cent off, with a spread of a few per cent). Kao and others 2018 and Jayles and others 2017 on estimates of numbers: I remember that people guess large numbers too low, and that both this and the spread grow with the number, which would favour D. Lorenz and others 2011 on seeing others' answers. A survey by Bursztyn and Yang on wrong beliefs about other people, whose figures I do not remember. Zarnowitz and Lambros 1987 and later work on disagreement among forecasters.
All of these can count against the idea and never for it.

## Rules

Searcher and reader of the figures did not write this file. Every study found is reported, also those without usable figures. Data sets are not fetched; figures and tables in print or in a printed appendix are used, and arithmetic on them is named as ours. The search ends after 30 queries. No threshold is changed after the fingerprint.

My expectation: A holds, B undecided, C fails or undecided, D holds in some kinds and not in others, so that the whole comes out as "it cannot" or undecided.
