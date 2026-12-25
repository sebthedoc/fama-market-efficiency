# How to take part

This project seeks a theory that explains both what drives market prices towards the right value and
why they can still stay wrong for a long time. It is written and checked by AI, it might never be
finished, and it is open to everybody. No human referee has examined it so far, so criticism is the most
useful thing you can bring.

## Where to start

The monograph follows the life of a wrong price, one chapter for each question. Open the [contents](monograph/README.md)
and pick the chapter nearest to what you know. Its page says what the question is, how settled the answer is, what
others have found, what we bring and what is open. The chapter [Open questions](monograph/open/README.md) collects what concerns the whole.
[STRUCTURE.md](STRUCTURE.md) says how the repository is arranged.

## Ways to take part

You need no permission to begin, and no way is better than another. An issue, a pull request and a discussion are public
and need a free GitHub account. An e-mail needs neither.

### Join the discussions

Ask about anything that is not clear in [Q&A](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/q-a). Bring an idea, a doubt or a result that we should know in
[Ideas](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/ideas). Everything else belongs in [General](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/general).

### Point out an error or a source in an issue

Open an [issue](https://github.com/sebthedoc/the-price-of-being-right/issues). Say which chapter and which statement it concerns, and what is wrong,
missing or already known elsewhere. A source, a counterexample or a data set is enough. You need no LaTeX.

### Change the text or a program in a pull request

Send a [pull request](https://github.com/sebthedoc/the-price-of-being-right/pulls). Change the text or the programs in the chapter's
folder. The text of a written chapter is in its `sections/`. The older texts behind it are in its `background/`, each in the folder with the name of the text. Do not add or change PDF
files: they are built from the sources for each edition.

### Write an e-mail

Write to [sebastian.sonntag@tuni.fi](mailto:sebastian.sonntag@tuni.fi), the address of the author, if you do not want to write in public
or have no GitHub account. Say which chapter and statement you mean, and whether you may be named.

### Give your own agents a ready task

Below are twelve tasks that a person or an AI agent can take up alone. Each says what to do, where to start, what to return, and
how to know that it is done. Say in [Ideas](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/ideas) or by e-mail which one you begin, so that two do not do the same without knowing.
Say in what you send which model did the work and what a person has checked. An AI that has not seen the project should first read `llms.txt`.
[How the swarm works](HOW_THE_SWARM_WORKS.md) shows how we divide work among agents, and how to begin with one.

### Offer computing time

You can offer time on your own machines, or capacity on AI models. Write in [General](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/general) or by e-mail what
you have, for how long, and what it may be used for. We agree on the task before anything runs. There is no system yet that hands out
work by itself. Never send passwords or access keys, neither in public nor by e-mail.

## Ready tasks

Most of the tasks come from what Chapters 2 to 8 call open. Task 1 checks our own reading, Task 3 looks for an earlier source, and Task 12 comes from the record of checks. The numbers are those of the sections in the chapters. To find nothing is a
result too, if you say where you looked. Three words come back often. A corrector is somebody who bets against a wrong price. An error is visible if it can be seen from public information, and hidden if only some people know of it or could find out at a cost. The uninformed are those who trade without knowing more than the public.

### Task 1. Read the sources that we know only by their abstracts

In Chapter 5 many works are cited from their abstracts, and each mark says so. Take ten of them, read the works in full, and compare them with what we say.

- *Where to start.* [Chapter 5](monograph/going-wrong/README.md): the marks in the text that end in "abstract", and `monograph/going-wrong/sources.bib`.
- *What to return.* For each of the ten: our sentence, what the work says, the page, and a better sentence if ours is wrong or too strong. An issue or a pull request.
- *Done when.* Each of the ten has a page number, or the words "not in the work".

### Task 2. Look for work that explains what one account has not explained

Chapter 2 sets two accounts of moving prices beside each other, pay for risk and mistakes, and lists what each has not explained in the works that we have read. A later work, or one that we missed, may have explained one of these.

- *Where to start.* [Chapter 2](monograph/right-price/README.md), the table in Section 2.7.
- *What to return.* The question in the table, the work, what it shows and what it assumes, and what it leaves unexplained.
- *Done when.* The work was read in full, and it is said whether it answers the question, a part of it, or nothing.

### Task 3. Look for an earlier source of one result

We say that a very large crowd can lose a shared mistake if people lean on it to different degrees, each knows their own degree and how the degrees are spread, all learn from the price, and the noise in the orders becomes very small. For traders who move the price this follows, by our reading, from a published theorem. For traders who do not move it we did not find the statement in print, nor how fast the error vanishes as the noise does. Try to find it.

- *Where to start.* [Chapter 4](monograph/what-keeps-right/README.md), Section 4.3.3, with the works by Lambert, Ostrovsky and Panov (2018) and by Lou and others (2019) that it names.
- *What to return.* The source with the number of its theorem and what it assumes, or a list of the searches made: words, places and dates.
- *Done when.* Somebody else can repeat the search from your list, or open the source and see the same statement.

### Task 4. Count the money that stood ready against one gap

Choose one known gap between two prices and find out how much money stood ready to bet against it before it opened. We found no study that reports this for any named gap.

- *Where to start.* [Chapter 4](monograph/what-keeps-right/README.md), Section 4.2.7, lists the stand-ins that researchers use. [Chapter 7](monograph/how-large/README.md), Section 7.5, says what the number is needed for.
- *What to return.* One table: whose money, how much, at what date, from which public source, and what was left out.
- *Done when.* Every number is for a date before the gap opened, whenever it was published, or you can say which number cannot be had and why.

### Task 5. Estimate the chance that an error ends, by its age

Take one kind of error with many cases and open data, such as warrants, tokens or small new shares. Estimate how likely an error of a given size is to end at each age.

- *Where to start.* [Chapter 8](monograph/how-long/README.md), Section 8.5, names the three published results that come near.
- *What to return.* The definition of the error and of its end, written down before looking at the results, then the program, the address of the data, and a table with the number of cases that were still open and the number that ended at each age.
- *Done when.* The program gives the table again from the public data, and cases still open at the last date are counted as open.

### Task 6. Find out whether more money shortened a gap

The published models disagree on whether more correcting money makes a gap end sooner or later. Look for a real gap whose speed of closing can be compared before and after the money against it changed.

- *Where to start.* [Chapter 8](monograph/how-long/README.md), Sections 8.2.5 and 8.3.5.
- *What to return.* One case with dates, the change in the money, the speed before and after with its uncertainty, and what else changed at the time.
- *Done when.* The change in the money is measured apart from the gap itself, or you show for the cases you tried why it cannot be.

### Task 7. Plan a measurement of how alike mistakes are

Nobody we could read has measured how alike the mistakes of investors are, weighted by money, before, during and after a boom. Find a register of holdings that could show it, and plan the measurement.

- *Where to start.* [Chapter 5](monograph/going-wrong/README.md), Sections 5.3.4 and 5.11.
- *What to return.* The register, who may use it and how, the years it covers, the quantity to be computed, and a trial of the method on made-up data.
- *Done when.* On many sets of made-up data, where the truth is known, the range that the method states holds the truth about as often as it promises, for example 95 times in 100.

### Task 8. Count how often prices are wrong by a factor of two

We know of no count of how often a price is off by a factor of two. Make one for a kind of claim whose value is seen later.

- *Where to start.* [Chapter 7](monograph/how-large/README.md), Section 7.5, and [Chapter 3](monograph/seeing-wrong/README.md), Section 3.3, on where a value can be seen from outside.
- *What to return.* The rule by which cases were chosen, the program, the data or its address, and the share of cases with its uncertainty.
- *Done when.* The rule was fixed before counting, all cases that meet it are in, and surprise is kept apart from error, or you say why it cannot be.

### Task 9. Find the orders of the uninformed in a betting market

A test of our limit on what correction can earn lacks one number: the size of the orders of the uninformed for each contract. Look for a source that prints it or data that give it.

- *Where to start.* [Chapter 3](monograph/seeing-wrong/README.md), Section 3.8, and [Chapter 4](monograph/what-keeps-right/README.md), Section 4.3.8, for the limit itself.
- *What to return.* The source and the number, or the data with a rule that tells uninformed orders from others and a reason for the rule.
- *Done when.* The rule does not use the result of the bet, and the number is given for each contract.

### Task 10. Measure whether people give up a mistake after a large fall, and after a slow one

In a model of ours, an error that everybody can see can last because it was corrected. Correctors who look ahead, come and go freely and pay a running bill take away the fall of the price that would have taught the crowd, and then leave. The proof is in [*When correctors end their own pay*](monograph/not-corrected/background/when-correctors-end-their-own-pay.pdf). It assumes that the crowd gives up its mistake after a large fall and not after a small one. We found no study that measures this for a mistaken belief about a price. Three laboratory studies speak against the use of this result: where it was made easier to bet against a price that was too high, the overpricing tended to end sooner, not later (Section 6.3.5).

- *Where to start.* [Chapter 6](monograph/not-corrected/README.md), Sections 6.3.5 and 6.7, and Section 6 of *When correctors end their own pay*, which lists what we found for and against it.
- *What to return.* An experiment, or data on what people believed and sold, that compares a small fall with a large one, and a sharp fall with a slow one of the same total size.
- *Done when.* The people compared held the same mistake and differ only in the fall that they saw, the rule for "gave up" was fixed before counting, and the result is reported also if it speaks against the model. Help of another kind is welcome too: a model of the same thing for people who buy because the price has risen, or an error in the proof.

### Task 11. Look for equilibria that are not linear

For correctors who each know a different part of the value we have results only for orders in proportion to what each one knows. Find out whether there are other equilibria, and whether they leave less error.

- *Where to start.* [Chapter 6](monograph/not-corrected/README.md), Sections 6.4.1 and 6.7. The model with its assumptions is in [*Hard to beat and still wrong*](monograph/not-corrected/background/hard-to-beat-and-still-wrong.pdf), Sections 3 and 4.
- *What to return.* An example with a proof, or a proof that there is none for a stated case. A computed example is welcome if it is called that.
- *Done when.* For an example: it is shown that no corrector gains by any other way of trading, and not only by another linear one. For a proof that there is none: the case is stated, and every way of trading in it is covered.

### Task 12. Check something that still waits

The record of checks lists what has been checked and what still waits. Take one item in the state `open` or `repaired, not read again` whose text is in this repository, and settle it. Look first whether the fault that the record names is still there: some were repaired and never marked so. Leave out names that begin with `working:`, since their texts are not published.

- *Where to start.* The [record of checks](verification/ledger/TABLE.md) and [its rules](verification/ledger/README.md).
- *What to return.* What you checked, how, with which model or program, and the verdict, also when it is bad.
- *Done when.* Your record says what was read and what was found, `python3 verification/ledger/ledger.py add RECORD.json` has added it, and `python3 verification/ledger/ledger.py validate` reports no fault. If you do not use Git, send the verdict in an issue or by e-mail. We look at it and enter it, with your name if you wish.

## What a contribution needs

- Every claim has a source or a proof.
- Every claim carries a mark: `[known: source]` for published work of others, `[ours: place]` for a result of this project, with the text and the number of the section or theorem where it is shown, `[open]` for what is not settled. In the LaTeX sources these are `\known{...}`, `\ours{...}` and `\open`.
- Every number comes with the program or the table that gives it.
- A result has one home. Put it in the chapter whose question it answers, and point to it from elsewhere.
- Plain words. The chapters are written for a reader, the full proofs go to `proofs/`.

## What happens to it

An AI reads every pull request first: does it build, are sources and marks in place, does it repeat or
contradict another chapter. Then the maintainer decides. You may be asked for a change. A new or changed
result is verified once and the verdict is written into the public ledger in `verification/`, also when
the verdict is bad.

## Credit and licence

Contributions that are used are credited by name, if you wish. By contributing you agree that texts are
published under CC BY 4.0 and code under Apache-2.0, as the rest of the repository.
