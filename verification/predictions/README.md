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

For each of Chapters 2 to 14 an AI wrote down what published studies should show if the chapter is right, and what would speak against it. It had read the chapter, which often names studies, and for some chapters background work too. It also knew the literature in general from its training. So none of these predictions is blind. Where a chapter has no result of its own to test, as in Chapters 9 and 14 and in most of Chapter 13, the file says what the accounts of others would lead one to see, or that nothing can be tested. The files are in the folders of the chapters. These are their fingerprints, so that everybody can then see whether a file was changed after today. The times are in UTC, on 25 December 2026, and say when a program of ours took the fingerprint.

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

These fingerprints were published only after the main searches for studies had been made and first verdicts had been written for all thirteen chapters. Our own working history stored the files of Chapters 4 and 8 before their searches, and those of the other eleven only afterwards. So they do not prove that the predictions came before the searches, and for that you again have to take our word. Once the files are out, the fingerprints show whether one of them was changed after this publication. The predictions of Chapters 3, 5, 6, 7 and 10 were frozen twice within minutes: names of working sessions were taken out of them, and in Chapter 7 the address of a file was changed. By our notes no prediction was changed, and for Chapters 3, 5, 6 and 7 this was before any search. For Chapter 10 two of our lists of searches give estimated times that begin before the freezing. The log of the work shows the first search for that chapter at 16:59:11, almost six minutes after it. A search for Chapter 4 on a neighbouring subject, what those who know earn together, had begun at 16:46:57, before the freezing for Chapter 10. By our log neither the writer nor the reader of the predictions had opened anything from it. That log is ours, so here too you have to take our word.

## Predictions whose fingerprint came out before the search

From now on the fingerprint of a new prediction is to be public before anybody searches for studies on it. These are the first fifteen. None of them is blind, as told below the table. For all of them the fingerprint came out before the search that was ordered to test them. But for twelve of them, all except the first two and the eleventh, a writer had already made searches for theories, or on the same subject or one close to it, as told below the table. The files follow with the outcomes. The time of freezing is in UTC, on 25 December 2026, by our own clock. The time at which this page got the lines is in the public history of the repository.

| About | File | Frozen | Fingerprint |
|---|---|---|---|
| Correctors who end their own pay, a result that comes with the next edition | `PREDICTIONS_2026-12-25_self-ending.md` | 18:16:30 | `9cf30a8825e58bf61a8314bb7518ede57c19e3402c29f2c9cb747184ad9a3e79` |
| Further predictions for six results, of Chapters 4, 6, 7, 8 and 13 | `PREDICTIONS_2026-12-25_round-1.md` | 18:16:30 | `8091d191b2a3b623c8117e27b070ee799e6f62416648143b8c14b9ab47b4822e` |
| Whether new units close the gaps of traded funds and receipts, and whether gaps close faster where more shares are traded, for Chapter 8 | `PREDICTION_UNITS.md` | 18:20:29 | `52900e3031a90f42d2f432baea9c94768191c8bd887b89855d1636a779199098` |
| How often lasting gaps between the prices of two claims on the same thing are ended, and what that depends on, for Chapter 8 | `PREDICTION_ENDS.md` | 18:22:47 | `cbba2ae08255578cee1a2974a90fd19eb355843cc15f24c92b7c8ab707ba62fd` |
| How the error answers to what institutions pay to trade, for Chapter 7, after the first prediction on cost had failed | `PREDICTION_7G_INSTITUTIONS.md` | 18:26:42 | `40bc56685863b6f34a926ce0b84f2b0b6beecf995ca1441b9058af4f8d38e154` |
| Whether a larger gap brings the end sooner when outsiders start it, and not when those in control do, for Chapter 8 | `PREDICTION_WHO.md` | 18:29:59 | `12581c3937e9d6d7982a444de616ed405078131b214e9c3e586255e2baba0418` |
| Whether the gap between a share and its future widens in proportion to the correctors whom a ban on short sales sends away, for Chapter 7 | `PREDICTION_ALONE.md` | 18:37:25 | `368d235068ef8538bf70b0262ebf1353c55ebcba429e2e3584b1e95a2f7c2c22` |
| Whether a gap opens again when a proposal to end it is refused, for Chapter 8 | `PREDICTION_REFUSED.md` | 18:37:25 | `a254e0af9a5cb17a81cecd04844eefecf6e90519f3bb43274225df785a0e2ab6` |
| Whether those who trade a known rule hold more of it when its gain falls, for Chapter 11 | `PREDICTION_11D_NEW.md` | 18:39:56 | `3ed4025af13014351fd9953ea2a9c5c259f9be03863c92804c6c2e177490ec66` |
| Whether the spread of a crowd's answers tells how far the crowd as a whole is off, for Chapter 5 | `PREDICTION_SHARED.md` | 18:41:36 | `18f33d307f3ae6eb2d4d94e04a943bf96e4d41f98e1533a0a67a07e8cfdc63cf` |
| Who has the money when a visible error has come and gone, for Chapter 10 | `PREDICTION_TAKERS.md` | 18:41:50 | `85ade1b8fdb982776b2d889bbb4727b899b9d5a70e267677fb7b723d33f3b4ac` |
| Who buys while the price of a bubble rises, new people or those who already hold, for Chapter 5 | `PREDICTION_GROWTH.md` | 18:46:50 | `239df7e2dcdc3e32c5be7ff09f7317aefc8011a7498a77dcf616a921a6694465` |
| Whether a lasting rise in demand widens a visible gap for good, for Chapter 7 | `PREDICTION_TIME.md` | 18:46:50 | `c6fa65784e59e5913c57a116d6769783790ab86408a462123e594a684bd48ad8` |
| Whether a cheaper bill closes a gap when the money of correctors is short, for Chapter 12 | `PREDICTION_ONE_CHANGE.md` | 18:49:14 | `cfeab367f0937ba16c47739fb9e60857154c1e5dc70a94de126ab7b790549b86` |
| What happens to the losses of beginners when those who trade against them get better means, for Chapter 6 | `PREDICTION_BEGINNERS.md` | 18:49:42 | `f4a91372f09713e55c41eee12a3f9e5a51da4f11d75d79fd5259dff83f59cbad` |

When the files are out, everybody can see that they were not changed after this publication. That the searches ordered to test them had not begun before it still rests on our word. For five of the six results in the second file there had been earlier predictions, and searches for studies on them. The writer had the names of the studies found, and knew the outcome of one earlier test, on the cost of correcting, which counted against us. By the rules in the file, a study that we already held or that the writer names as known cannot count for us, but it can count against us. The third file names two studies that its writer had read, and says which part was written after seeing one of them. The fourth was written after its writer had counted such ends in studies of three kinds of gap. The file names the studies, and they cannot count for us. The fifth was written after the first prediction on cost had gone against us, with another measure of cost, and by two writers who knew that outcome. It does not take the first outcome back. The sixth uses the words and rules of the fourth, and was written after the search on the fourth had been ordered. By our log its writer had seen no result of that search. The eighth uses the words and rules of the fourth too. It names a study whose draft its writer had read, on what became of the discounts of funds after attempts to open them. That study is near to its question and cannot count for us. The writers are AIs that knew the field from their training and had read texts of ours that name findings, so none of these predictions is blind.

Searches that writers had made before, by our log:

- The fifth file. One of its two writers made a web search on its subject at 18:09:23. The summary showed that studies of the smaller price steps of 2001 disagree on what institutions paid, and that one study found analysts' forecasts more informative afterwards. The file tells this.
- The seventh file. The same writer had made eight searches by then, from 18:09:21 to 18:28:37, and the file lists them. The eighth was near to its question, on gaps in price when correctors are kept away by a ban.
- The third, the fourth, the sixth and the eighth file have one writer, who had searched for theories. Nine searches from 18:09:53 to 18:12:17 came before all four files. They were on correction that makes errors last, on capital that comes slowly and on people who force funds to open, which is close to the question of the fourth. A dissertation on that subject was fetched at 18:12:29, and parts of it were read at once. They reported that funds which were liquidated had larger discounts before, and that 25 of 42 proposals to restructure funds in four years succeeded. The fourth file does not say that its writer had seen this.
- Eight more searches for theories by that writer, from 18:26:20 to 18:26:37, came before the sixth and the eighth file. They were on the question of the sixth. In them and in the pages read after them the writer met some counted facts. The search ordered to test the fourth file had begun when the eighth was written, and by our log its writer had seen no result of it.
- The ninth file. The writer of the draft had made sixteen searches from 18:25:46 to 18:26:40, two of them near to its question, at 18:25:52 and 18:26:40, on how the gain of a rule falls after it is published and on luck in published gains. The file tells this. Its bounds were set by somebody who knew the figures of the best known study, and that study cannot count for us.
- The tenth file. Its writer made four searches between 18:39:36 and 18:39:38, on what investors believe and how alike they trade, after the file was finished and before it was frozen. By our log the file was not changed after them.
- The twelfth file has the same writer as the tenth and was written after those four searches. One of them, on private investors who trade alike, is near to its question. The file tells this.
- The thirteenth file has the same writer as the seventh and was written after the same eight searches, none of them on its question. The file tells this. It also says that one study already known to its writer speaks against the prediction.
- The fourteenth file. Its writer had made three searches from 18:40:07 to 18:40:09, none on its question. The nearest was on taxes on trades. Two of the papers found were opened in part afterwards. The file lists all this.
- The fifteenth file. Its writer had made one search for theories near to its question at 18:32:06, and others on people who follow the price. A strict reader of the text behind it had made five more on its subject, from 18:38:22 to 18:39:31, and had opened a study of day traders in Taiwan. The writer had the report of that reader, with its findings, before the file was frozen. The file tells this, and also that a first form of it, which was never frozen, had wrongly said that there was no search on the question.

The third, the fourth, the seventh, the eighth, the twelfth, the thirteenth and the fourteenth file say in their first line that they were written before any search, the sixth that it was written before any search result was seen, and the fifth says in its first paragraph that it was written before any search for it. For these nine that is true only of the searches ordered to test them. The first two and the eleventh say that their writer made no search, and our log agrees. The tenth says in its first line that it was written before any search, and that is right. But its third line says that there would be none before the fingerprint was public, and there were the four told above. We leave the files as they are, since they are frozen. Nor do they name every study that the writers had met. The dissertation reports Brauer (1984 and 1988), Brickley and Schallheim (1985), Barclay, Holderness and Pontiff (1993), Del Guercio, Dann and Partch (2003) and Cherkes, Sagi and Wang (2009), and none of the four files of that writer names them. Every study that we know a writer had met before the test may count against these predictions and never for them.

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
