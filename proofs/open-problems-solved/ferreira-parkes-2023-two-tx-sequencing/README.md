# No fixed order of trades protects two users

Can a rule for the order of trades protect two users?

*Who asked.* Matheus V. X. Ferreira and David C. Parkes, Credible Decentralized Exchange Design via Verifiable Sequencing Rules, [arXiv 2209.15569](https://arxiv.org/abs/2209.15569), version 2 of 17 April 2023, page 6, footnote 5 (also STOC 2023):

"With a single user transaction in the block, our greedy sequencing rule ensures the miner cannot obtain risk-free profits. Our impossibility constructs an attack on any sequencing rule when blocks contain three or more user transactions. We leave as an open question the case where blocks have two user transactions."

*The answer.* No rule that fixes the order without using chance protects two users. Rules that draw the order by chance are another question of the authors, in their Section 6, and are not answered here.

*What it means for prices and markets.* On an automatic exchange the price moves with every trade, so it matters who trades first. Whoever puts the trades of the next moment together, the miner, can add trades of their own and choose the order. To stop this, one can prescribe a rule for the order that everybody can check, and that does not look at who sent which trade. The theorem says that this is not enough, already with two users. The miner sends several trades that look the same as those of the users. In every order some of these equal trades get better prices than others. The miner says afterwards that the good ones were theirs, and nobody can tell.

*An example with invented figures.* A pool holds $14$ units of a stock and $14$ of money, and its rule keeps the product at $196$. One user buys $3$ units of stock, another sells $2$. The miner adds two more purchases of $3$ and three more sales of $2$. So the block has three equal purchases and four equal sales. Suppose the rule always lets a purchase follow when the pool is at or above its first stock, and a sale otherwise. This is the kind of rule that the authors use. The order is then buy, sell, sell, buy, sell, buy, sell. The purchases cost $3.82$, $3.27$ and $3.82$ in money, and the sales bring $2.74$, $2.01$, $2.33$ and $2.74$. The miner takes the two cheapest purchases for $7.09$ and the three best sales for $7.82$. That leaves as much stock as before and about $0.73$ more money. The users are left with a dear purchase and the worst sale.

*The exact theorem.* The pool starts with $14$ units of each of two tokens, and trades keep the product of its holdings at $196$. The block consists of three purchases of $3$ units of the first token and four sales of $2$ units, without limits on the price. In each of the $35$ orders of these seven trades one can give two purchases and three sales to the miner, and one purchase and one sale to the users, so that the miner ends with the same amount of the first token and at least $217/1020$, about $0.21$, more of the second.

So for every rule that names an order from the pool and the list of trades, without seeing who sent which, there is a block with two trades of users in which the miner gains without risk. The miner can fix the block beforehand. Only which of several equal trades is whose depends on the order, as in the proof of the authors for three users.

*What it does not say.* Nothing is said here about rules that use chance, or about how large such gains are on real exchanges.

*Lean.* The file is [Main_allM.lean](Main_allM.lean), and the theorem to read is `FerreiraParkesTwoTxFull.impossibility_two_user_tx`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/ferreira-parkes-2023-two-tx-sequencing/Main_allM.lean`. Lean goes through all $35$ orders in exact fractions. A second file, Main.lean, has results for blocks of four trades that the answer does not need. The figures of the example were computed apart from Lean.

*Known before.* The model, the rule that protects one user and the attack with three are the work of the authors. Li, Zhang, Li, Chen, Chen and Deng (2023) study how a miner finds the best attack under the rule of the authors. They do not treat this question.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at later work of the authors, at works that cite the paper, and at the web by title, authors and topic. We found no earlier solution. Not opened: the text of the STOC proceedings. OpenAlex and Google Scholar did not give their lists.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
