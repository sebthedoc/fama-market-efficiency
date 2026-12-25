# Predictions that were written down first

This project studies why prices are wrong and how long they stay wrong. Some of its ideas were turned into predictions and then held against figures in published studies by others, or in one case against a computer experiment. These files say what we expected, and what would count against it. Most of what is in them was written before we looked up the outcomes for the test. Some parts were added later, when figures had been seen, and in several sets the writer already knew some outcomes. Both are said below for each file. They are the working files themselves, unchanged, so they are written for ourselves and mention other files that are not public. Many of the ideas in them turned out wrong. Read them as a record and not as results: what we hold today is in the [monograph](../../monograph/README.md).

## What the times prove, and what they do not

They do not prove to an outsider that the predictions came first. The times come from the clock of our own computer and from the history of a working repository that is not public. The files were published on 25 December 2026, after the outcomes were known. You have to take our word for the order.

What the files do allow is this. You can compare each prediction with the short outcome in the table. For some sets a ledger record or a text gives more. The full reports on the outcomes are not in this folder. You can read what the writer had already seen. And whoever keeps a fingerprint from today can see later whether a file was changed. The public history of the repository shows it too.

Our own history does not show the order for all of them either. In five of the nine sets it stored the prediction before the report of the outcome. In one of these five, *trading-volume*, the second file shows that the first idea had already failed a minute before the first file was stored. Published figures that decided against it had stood in another of our files since 07:33:24, more than two minutes before. So there too the order rests on our word. In the other four both were stored together for the first time, and only the words of the files say which came first.

To know a published figure and forget that one knows it is not possible for a person, and an AI model may have met the studies in its training. So even a prediction that was stored first need not be blind.

## The nine sets

All times are in UTC. Clock times inside the files are local time, two hours later. "Stored" is the time at which our working history first had the prediction, or first had a file with the figure or verdict that decided it. The report on the outcome can be a few minutes later.

| Set | What was predicted | Prediction stored | Outcome stored | Outcome |
|---|---|---|---|---|
| [closing-speed](closing-speed/PREDICTION.md) | How fast a gap closes that everybody can see | 25 December, 07:36:06 | 07:42:00 | One of four predictions was refuted, on closed-end funds: where a gap is one per cent larger, it closed faster by 1.41 per cent (standard error 0.16) in points a year, and less than one half was predicted. The figures come from one unpublished working paper and are before trading costs. One was not refuted, and two could not be tested. [Ledger](../ledger/README.md): V-00044, `fail` |
| [large-moves](large-moves/CANDIDATE.md) | Which sudden moves come back | 25 December, 07:20:30 | 07:25:42 | Of five predictions, F4 failed and F3 could not be told from its rival. F1, F2 and F5 were given up as tests: F1 could not have failed, F2 gave a wrong size, and F5 does not follow from the idea. The formulas had errors too, and the idea was dropped. V-00017, `fail`; V-00018, `partial` |
| [trading-volume](trading-volume/PREDICTIONS.md) | Why so much is traded | 25 December, 07:36:06 | 07:38:53 | Refused by its own rule. The two ideas in the [second file](trading-volume/PREDICTIONS_2.md), stored together with the outcome, failed as well |
| [gap-map](gap-map/RULE.md) | Whether our division of gaps explains why published models disagree | 25 December, 07:53:39 | 07:56:22 | It does not, as the writer had expected. The predictions for real cases in Part 2 have not been tested. An [earlier version](gap-map/CASES.md) of 07:42:00 became void by its own rule |
| [learning-machines](learning-machines/FREEZE.md) | How wrong prices are when learning programs do the correcting. A computer experiment, not a market | 24 December, 21:37:52 | 21:58:14 | Dropped by its own rule: what remained was already known |
| [bubbles](bubbles/FROZEN.md) | Whether premiums of one kind end at about the same time | 25 December, 07:31:40 | the same | Undecided, too few dated cases |
| [ten-cases](ten-cases/FORMULA.md) | The size of the error in published cases, by one formula, with its [inputs](ten-cases/INPUTS.md), [program](ten-cases/predict.py) and the [sizes that it predicted](ten-cases/PREDICTIONS.out) | 24 December, 21:27:43 | the same | Not passed. The files list thirteen cases, of which ten could be scored. Since edition `v50.1` we say that three of the ten cases could not test the formula, and that the other seven could not tell it from a plainer rule ([change log](../../releases/CHANGELOG.md)) |
| [lost-analysts](lost-analysts/K4-PREDICTIONS.md) | Which markets stay worse after they lose those who correct prices | 24 December, 21:45:25 | the same | Undecided |
| [visible-bills](visible-bills/SHOWN-PREDICTIONS.md) | Whether people pay less for trading once they are shown what it costs them | 24 December, 22:02:37 | the same | Failed by its own rule: where it was measured, the payments mostly fell by about 5 to 20 per cent of their size, or not at all, and the line had been set at a quarter |

## Things to know about single files

- *closing-speed.* The session that judged the outcome had written the prediction. It had not collected the figures. It had already seen a figure on closed-end funds that leaned against the prediction that was then refuted, and the file says so. Conditions that were found missing in the text are in an [addition](closing-speed/ADDITION.md), stored at 07:40:51, before the outcome. They did not change the score.
- *large-moves.* This is the first stored version. It already has a note on one published table, which was opened after the predictions had been written and was not counted. A later version adds other notes. We compared the two, and the predictions are the same.
- *trading-volume.* The second half of the first file was written after the first search summaries had been seen. The file says so. The second file was written after the first idea had failed, when the published responses of volume to cost were already known.
- *bubbles.* The file was changed after it was frozen, and says so. Two tests were added after the collection had begun, and a second list of firms was used after several end dates had been seen. The verdict is undecided under both lists.
- *ten-cases.* The writer knew most of the outcomes, and the formula stands here in its second version. The first was not kept, only its fingerprint (`bc97ba6b42dc390ce440dd9161c3824461efbf751a0947058f16670f3c9502c6`).
- *bubbles, lost-analysts, visible-bills.* The files name what the writer had already seen or believed.

## What is not here

Three more sets that we know of are not here. The first is on how the size of an error goes with the cost of correcting it. It failed as a test by its own rules: only three published cases could be read where four were required. In the only one that touches hidden errors the power was -0.23 by the average spread (standard error 0.11, our conversion of figures in a working paper of Lee and Watts, 2018), where we had predicted one third. That is only just more than two standard errors below zero, but by our own rule it counts against us. The second is on how correctors' money and news change the speed at which a gap closes. It could not be tested: one pair of figures was found where five were required. The third is a rule for testing whether a limit on positions raises the error more than a charge does. No market that we examined met the rule, and the [book of proofs](../../proofs/README.md) calls the prediction untested. The predictions that are made for each chapter from its text are not here either. They are to follow with their chapters, and their [fingerprints](#predictions-for-the-chapters) are below. We looked through our working files for sets like these, but cannot promise that the list is complete.

## Predictions for the chapters

For each of Chapters 2 to 14 we wrote down, from the text of the chapter alone, what published studies should show if its results hold, and what would speak against them. The files come out with the chapters. These are their fingerprints, so that everybody can then see whether a file was changed after today. The times are in UTC, on 25 December 2026, and say when a program of ours took the fingerprint.

| Chapter | Frozen | Fingerprint of its predictions |
|---|---|---|
| 2, `right-price` | 16:54:13 | `115399c6085e88c635d89c34e8f94cc49956c67d544e9787e6db87242d2361c5` |
| 3, `seeing-wrong` | 16:53:27 | `122f850f1cbc62234561689b7a9da807c18b82f14ab42d08871fbde90bfb7a39` |
| 4, `what-keeps-right` | 16:42:28 | `946a31d41cbe1e578e5567ce2c40f654f2ae36c5b7687beaf494b9aff315448e` |
| 5, `going-wrong` | 16:53:27 | `3390047e4d5a447198e666a732ff4c59334ece17e70ca544c8ba8927ae3281a3` |
| 6, `not-corrected` | 16:53:27 | `a9c45f9dc12d149d437c52249060c7c8695cd4ad3a89e1923587c789f4048e9f` |
| 7, `how-large` | 16:53:27 | `77fb55f1975a9dafd618f0a7609301b93bb4b03ee3a993595bc146ec8fe6e83e` |
| 8, `how-long` | 16:42:28 | `feb887b050cb56dd87446832b35a3fe8b47fe2a1773b4a93e2b56301783d5a35` |
| 9, `fast-moves` | 16:57:26 | `73b78b4bf7104d6474540f367e313157b4fd5960ab097b44ef0fce3cd2b0a4f8` |
| 10, `who-pays` | 16:53:27 | `dc0add8cf1b55fdfac69edd2abd6862c0f0567c1cb208fc823460fbbb9092155` |
| 11, `learning` | 16:54:13 | `48c76ac91c8d5a5a7f0597c96fede0f8ee4e14b712716a9311c5825e3f01e9aa` |
| 12, `what-helps` | 16:54:13 | `c2cb2868e956c92ebe45b7b4d99985c3fd4aff719be392b141992a2de8d5302e` |
| 13, `markets` | 16:57:26 | `9246a8d5d82fe78b4bad793a0effd63075f69ffed3c6e26a8d1f55ea274db1fd` |
| 14, `open` | 16:54:13 | `10896de012cf7c02b09d30e606bbd6315fffd84219a261e910a681de13283fbb` |

These fingerprints were published only after the searches for studies had begun. So they do not prove that the predictions came before the searches, and for that you again have to take our word. Once the files are out, the fingerprints show whether one of them was changed after this publication. The predictions of Chapters 3, 5, 6, 7 and 10 were frozen twice within minutes: names of working sessions were taken out of them, and in Chapter 7 the address of a file was changed. By our notes this was before any search on them, and no prediction was changed.

## Fingerprints

They are SHA-256, and `shasum -a 256 FILE` gives them. Those of *closing-speed/PREDICTION.md* and *large-moves/CANDIDATE.md* also stand in the ledger, in records V-00044 and V-00017.

| File | Fingerprint |
|---|---|
| `bubbles/FROZEN.md` | `4f710797c08127835ee32f4e2aaf97b51ce4cc4e4e88236874c55bbd768bcee3` |
| `closing-speed/ADDITION.md` | `dcb728d546ae94057b4bee60140f6440daea40467548b5aabe417365eebf348e` |
| `closing-speed/PREDICTION.md` | `1c5c467f5a916ca24996faa045cf1f0b61aacbf91bdbad2c87f5de0cc3742d2e` |
| `gap-map/CASES.md` | `cc753eab8d3747f39e3b982b16d153cd08b65d3cec711dc4791cb4f96040506c` |
| `gap-map/RULE.md` | `5b2863550a80a607a0d156b76a34fba80d56902887a1877b1f0c71fc7aa43a7d` |
| `large-moves/CANDIDATE.md` | `5fb32737266a56a89bc92d9a3ccb2055e31079850f2a080d837ddd1d22de0caa` |
| `learning-machines/FREEZE.md` | `b22bdcf87d4f88ba9249a09592e928da4979ced72bb1468b09c46e720b98f981` |
| `lost-analysts/K4-PREDICTIONS.md` | `886f59f166a3f0ecd46dbb845ccb51f86aece496555dcd8089989fbccc17f273` |
| `ten-cases/FORMULA.md` | `ac3590ff6e72c734872c24859121bf51b80509aeb87237a5ef718adb3d00a102` |
| `ten-cases/INPUTS.md` | `092b6b8ad1aaade380f1d782cea0e83bf9920778e27e3c03f288fb944756f8ac` |
| `ten-cases/PREDICTIONS.out` | `7b3befbdad0c2e926398d889b045a48b990afdca4de8e9c2389233a6fd4957b5` |
| `ten-cases/predict.py` | `1dcd0ecef0965ab362ff749ce28693456e08f9fa784e01b4da1e5d255657ad25` |
| `trading-volume/PREDICTIONS.md` | `ce09477149f706b3421d2312437aee17d128b4a467f2e00145608a4d02912038` |
| `trading-volume/PREDICTIONS_2.md` | `567c9f1c7eb92f3cfa8f363cb433acc94e687be641dddcb736e4b0f6154514ff` |
| `visible-bills/SHOWN-PREDICTIONS.md` | `362918fc9f0f293c18d16606f4d950f55ee90fef6c1fa145344c1436632a1292` |
