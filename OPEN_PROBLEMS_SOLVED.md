# Open problems solved

Other researchers wrote in print that these eight problems were open. We have solved them, and the computer program Lean has checked the mathematics of each answer. For each problem this page gives the words in which it was asked, the answer, what it means for prices and markets, the exact theorem, what Lean has checked and what it has not, what was known before, and how we looked for an earlier solution.

If you know an earlier solution or find an error, please [tell us](CONTRIBUTING.md). We will say so here.

| Problem | Who asked, when | Answer | Whole or part | Lean |
|---|---|---|---|---|
| [1. If it pays to fix how often each grade is given, does it also pay to give some grades by chance?](#problem-1-whoever-gains-by-fixing-the-shares-of-the-grades-gains-by-mixing-them) | Kamenica and Lin, 2025 | Yes: if fixing the shares of the grades pays whoever gives them, so does letting chance decide some of the grades. | whole | [Main.lean](proofs/open-problems-solved/kamenica-lin/Main.lean) |
| [2. Is it enough that an adviser with a known interest names one action?](#problem-2-an-adviser-who-only-says-what-to-do-can-leave-something-out) | Lipnowski and Ravid, 2020 | No: some results of honest talk with an adviser cannot be had if the adviser only names one action to take. | whole | [Main.lean](proofs/open-problems-solved/lipnowski-ravid/Main.lean) |
| [3. Can a market climb back from a fire sale and still stop too low?](#problem-3-after-a-fire-sale-the-way-back-can-end-too-low) | Bertschinger, Hoefer, Krogmann, Lenzner, Schuldenzucker and Wilhelmi, 2023 | The conjecture is right: after a fire sale, buying back step by step can stop at a price where nobody wants to stop. | whole | [Main.lean](proofs/open-problems-solved/fire-sale/Main.lean) |
| [4. Does a bettor ever gain by adjusting the stake less often?](#problem-4-waiting-longer-before-adjusting-a-bet-never-helps-growth) | Hsieh, Barmish and Gubner, 2018 | The conjecture is right: the longer a bettor must wait before adjusting the stake, the slower the best possible growth, or at most as fast. | whole | [Main.lean](proofs/open-problems-solved/betting-frequency/Main.lean) |
| [5. Can the formula of every automatic market maker be made concave?](#problem-5-a-market-maker-whose-rule-has-no-concave-formula) | Frongillo, Papireddygari and Waggoner, 2023 | The conjecture is right: some automatic market makers have no concave formula that fits all their reserves. | whole | [Main.lean](proofs/open-problems-solved/market-maker/Main.lean) |
| [6. Does a high enough cost of trading stop sellers from buying back?](#problem-6-no-cost-of-trading-always-stops-sellers-from-buying-back) | Deep and Rachev, 2026 | Yes: if the effect of a trade on the price fades slowly at first, no cost of trading rules out that sellers buy back. | whole | [Main.lean](proofs/open-problems-solved/flat-impact/Main.lean) |
| [7. Does the shortcut for the best use of limited attention always give the true answer?](#problem-7-a-shortcut-for-the-best-use-of-attention-is-not-always-exact) | Tanaka, Zinage, Ugrinovskii and Skoglund, 2022 | No: the shortcut for finding the best way to watch moving values can promise a lower cost than any fixed way of watching reaches. | whole | [Main.lean](proofs/open-problems-solved/relaxation/Main.lean) |
| [8. Can a cleverer way of watching a moving value do with less information?](#problem-8-the-least-information-that-it-takes-to-follow-a-moving-value) | Tanaka, Skoglund and Ugrinovskii, 2017 | The conjecture is right: in the long run no way of watching a moving value needs less information than the best linear one. | whole | [TSU/Main.lean](proofs/open-problems-solved/tanaka-conjecture/TSU/Main.lean) |

Each problem below opens when you press its heading.

## Problem 1: Whoever gains by fixing the shares of the grades gains by mixing them

*Who asked.* Emir Kamenica and Xiao Lin, Commitment and Randomization in Communication, [arXiv 2410.17503](https://arxiv.org/abs/2410.17503), version 3 of 13 November 2025, last paragraph of Section 5, page 13:

"In Online Appendix B.3, we analyze whether partial commitment being valuable (i.e., mandating a curve yields a strictly higher payoff than discretionary grades) implies that randomization under partial commitment is valuable (i.e., among the schemes that yield the mandated curve, every scheme that is optimal is unfair). Under the assumption that the school's preferences are supermodular, we establish that this is indeed the case (Theorem 6). Whether the conclusion of this result holds when preferences are not supermodular remains an open question."

The question stands in versions 2 and 3. It is no longer in the authors' version of October 2026, and neither is Theorem 6. That version gives no answer to it: its note 23 says only that their Theorem 1 does not imply that a school bound to a curve will grade unfairly.

*The answer.* Yes: the conclusion of Theorem 6 holds for every Sender, supermodular or not. The condition on the Receiver stays as in their theorem: it holds for almost all payoffs of the Receiver.

*What it means for prices and markets.* Think of an agency that rates new bonds and is paid when buyers buy. If it may give any grade it likes, buyers know what it wants and trust it less. Suppose that it can bind itself to one thing that everybody can count: how large a share of the bonds gets each grade. The theorem says that if this promise earns the agency anything beyond plain talk, then a rule by which equal bonds always get equal grades is not its best one. It earns more when chance gives some bonds a better grade than others of the same quality. So where such a promise pays, unequal grades for equal bonds need not be a mistake: they can be what serves the agency best. Fixed shares of grades do not by themselves make the grades fair. This holds for almost all payoffs that the buyers may have. The model has one who grades and one who reads the grades, and no market price in it: how a price forms from the grades is another question.

*An example with invented figures.* Of all bonds 60 percent are bad, 20 percent are good and 20 percent are very good. A buyer gets $1$ from leaving a bad bond or from buying a good or very good one, and $1/5$ from the wrong choice. The agency gets nothing if the buyer leaves the bond. If the buyer buys, it gets $1/2$ for a bad bond, $9/10$ for a good one and $1$ for a very good one. A third choice, which the buyer never takes (it gives the buyer $0$, and the agency $1/2$, $1$ and $2/5$), makes this a case that Theorem 6 does not cover. With plain talk the agency gets $0$. With fixed shares and equal grades for equal bonds it gets at most $0.38$ on average, by telling the bad bonds from the rest. If it gives three of every five bad bonds, drawn by chance, the same grade as the good and the very good ones, the buyer still does best to buy what has that grade, and the agency gets $0.56$.

*The exact theorem.* There are finitely many states $\omega$, actions $a$ and messages $m$, at least one of each. The prior gives every state a chance above zero. The Sender (here the agency) chooses for each state the chances of the messages, and the Receiver (the buyer) for each message the chances of the actions. The Sender's payoff $u_S(a,\omega)$ and the Receiver's payoff $u_R(a,\omega)$ depend on action and state. Three payoffs of the Sender are compared, each the highest over the equilibria of its kind:

- $V_{\mathrm{talk}}$: plain talk. The Receiver's answers are best given the messages, and the Sender cannot gain by any other way of sending messages.
- $V_{\mathrm{curve}}$: fixed shares. The same, but the Sender is compared only with ways of sending that give every message the same total chance.
- $V_{\mathrm{part}}$: fixed shares without chance. As $V_{\mathrm{curve}}$, but only equilibria in which each state sends one message for certain.

Then for almost every $u_R$ with values from $0$ to $1$, and for every $u_S$:

$$
V_{\mathrm{curve}}\gt V_{\mathrm{talk}}\quad\Rightarrow\quad V_{\mathrm{curve}}\gt V_{\mathrm{part}}
$$

"Almost every" means all but a set of volume zero. That set depends on the prior and not on $u_S$. It is enough that no two actions are equally good for a Receiver who knows only that the state lies in some given group of states. This is the condition that the authors use too.

*Why.* Take the best equilibrium with fixed shares and without chance. If no state would rather send the message of another, it is an equilibrium of plain talk as well, so fixed shares without chance earn no more than plain talk. If some state would, one can give each message a price such that no state gains by a change once the price is paid, and such that one state that would like to change is just indifferent. Let that state send the other message with a small chance. The Receiver's answers stay best, the new way of sending is best among all with the same shares, and the Sender earns more.

*Lean.* The file is [Main.lean](proofs/open-problems-solved/kamenica-lin/Main.lean), and the theorem to read is `PartialCommitment.commitment_to_curve_values_randomization`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kamenica-lin/Main.lean`. Lean checks the whole theorem above, with the words "almost every". It writes each of the three payoffs as a least upper bound where the paper says maximum. That the maximum is reached, so that the two are the same number, is shown on paper; for $V_{\mathrm{part}}$ it is in the Lean file. The example is not in the Lean file: it was computed in exact fractions.

*Known before.* The model, the three payoffs, the condition on the Receiver and the result for supermodular Senders are the work of the authors. Lin and Liu, Credible Persuasion (*Journal of Political Economy*, 2024) study ways of sending that no change with the same shares of messages improves, and give the test by cycles on which our proof rests. Prices from the absence of a gaining cycle are known from Rochet (1987) and, before that, from the theory of optimal transport.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read the newest version of the paper on the pages of both authors, looked through the lists of the authors' later papers, and went through the works that cite the paper (12 in Semantic Scholar; five of them searched in full text by words, the others by title and abstract) and those that cite Credible Persuasion (38, by title). They also searched the web and Zenodo by title, authors and topic. We found no earlier solution. Not everything was open to us: Google Scholar was not used, OpenAlex and the search of arXiv gave no answers on that day, slides or recordings of talks were not found, and of one near paper (Kreutzkamp and Lou, *Journal of Economic Theory*, 2025) we could see only the abstract.

*The proof.* It is written out for people in [PROOF.md](proofs/open-problems-solved/kamenica-lin/PROOF.md). The formal statement was held against the printed words, and the proof on paper was followed step by step, by an AI session that had no part in either. No human referee has examined it. The proof also stands as [a short text in PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/main/proofs/open-problems-solved/kamenica-lin/kamenica-lin.pdf).

## Problem 2: An adviser who only says what to do can leave something out

*Who asked.* Elliot Lipnowski and Doron Ravid, Cheap Talk With Transparent Motives, *Econometrica* 88(4), 2020. The question is in the Online Supplement, Appendix C.2.3, page 6. We read the published version with its supplement:

"Second, any S equilibrium payoff is attainable in an equilibrium in which S recommends pure actions that are followed with positive probability. Whether this result holds in general for payoff pairs is an open question."

(S is the adviser. A payoff pair is what the adviser gets and what the client gets.)

*The answer.* No: there is a case with six states and five actions in which a payoff pair of an equilibrium is lost as soon as the adviser may only name actions.

*What it means for prices and markets.* Think of a seller who is paid for every sale, whatever the share is worth, and of a client who knows this. The paper shows that whatever such a seller can earn, they can earn by naming one action each time. The question was whether this also holds for what the seller and the client get together. It does not. In our case the client does as well as is possible only if the messages leave the client undecided between two good actions, one that pays the seller and one that does not. A bare "buy" or "do not buy" cannot say that. So a rule that lets an adviser say only what to do can take away an outcome that was possible before. The example is made up and has ties in its payoffs, and it does not say how often this happens in real advice.

*The exact theorem.* There are six states $(i,j)$ where $i$ is 1 or 2 and $j$ is 1, 2 or 3, all equally likely. The client has five actions, $h_1,h_2,l_1,l_2,l_3$. The adviser gets $1$ if the client takes $h_1$ or $h_2$, and $-1$ if the client takes $l_1$, $l_2$ or $l_3$. In state $(i,j)$ the client gets $1$ from $h_i$ and from $l_j$, and $0$ from the other three. The adviser sees the state and sends a message, and the client then acts. Equilibrium is as in the paper (page 1635): beliefs follow the rule of Bayes, the client takes only actions that are best given the belief, after every message, and the adviser sends only messages that are best for the adviser. Both may choose by chance. Then the pair in which the adviser gets $0$ and the client gets $1$ on average belongs to an equilibrium, but to no equilibrium in which every message sent is the name of an action.

*Why.* In the equilibrium the adviser tells the state, and the client takes $h_i$ or $l_j$ with equal chance. If only actions may be named, there are at most five messages for six states, so two states share a message. For the client to get $1$ on average, the action must be good in both states, and two states have at most one good action in common. So that message leads to one action for certain, worth $1$ or $-1$ to the adviser. But all messages that are sent must be worth the same to the adviser, which here is $0$.

*Lean.* The file is [Main.lean](proofs/open-problems-solved/lipnowski-ravid/Main.lean), and the theorem to read is `PureRec.answer_any`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/lipnowski-ravid/Main.lean`. Lean checks it for every message set, finite or not, that contains the actions and has room for six messages. The message set of the paper is of this kind. In the file the adviser uses finitely many messages in each state. Nothing is lost by this: the equilibrium found uses six messages, and naming actions uses at most five. The paper also asks that each action named is taken with positive probability. Lean shows that the pair is lost even without that.

*What the answer leaves open.* The example has ties in the payoffs: several actions pay the same, only $0$, $1$ and $-1$ occur. The paper asks whether the result holds in general, and one case is enough to say no. Whether it holds for almost all payoffs is not answered here.

*A remark outside the checked theorem.* Five actions are the fewest for such a case: with at most four actions, or at most four states, every payoff pair can be had by naming actions. This is ours, it is proved on paper only, and it is not in the Lean file. Whether five states are enough for a case like this one we do not know.

*Known before.* The model, the result for what the adviser alone gets (Proposition 2 of the supplement) and the question are the work of the authors. They also prove that every payoff pair can be had with messages that each name a mix of at most two actions in equal parts (Proposition 3 there). Our equilibrium is of that kind. Habu, Lipnowski and Ravid (*Journal of Economic Theory*, 2024) show for another model, repeated games in which one side knows more, that a result for the informed player need not carry over to the other one.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the pages, later papers and slides of both authors, at the sentences in which 134 works cite the paper (Semantic Scholar), and at Crossref, Zenodo and the web by title, authors and topic, also for corrections, lecture notes and theses. We found no earlier solution. Not everything was open to us: Google Scholar was not used, OpenAlex and the search of arXiv gave no answers on that day, and most of the citing works were seen only by their title and the sentences that cite the paper.

*The proof.* The paragraph 'Why' above is the whole argument. Two AI sessions that had no part in it held the formal statement against the printed words and followed the proof. No human referee has examined it. The proof also stands as [a short text in PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/main/proofs/open-problems-solved/lipnowski-ravid/lipnowski-ravid.pdf).

## Problem 3: After a fire sale the way back can end too low

*Who asked.* Nils Bertschinger, Martin Hoefer, Simon Krogmann, Pascal Lenzner, Steffen Schuldenzucker and Lisa Wilhelmi, Equilibria and Convergence in Fire Sale Games, AAMAS 2023, pages 215 to 223. We read [arXiv 2206.14429](https://arxiv.org/abs/2206.14429), version 3 of 26 May 2023, page 9:

"We conjecture that there are fire sale games with two agents, for α = 1 and monotonic prices or α ∈ (0, 1) and convex prices, in which the best-response function is not continuous from below. Then given a state where all agents want to increase their strategies, sequential best-response dynamics might not reach an equilibrium in the limit."

The conference print was not open to us.

*The answer.* Yes, in both cases, and the way back does miss the equilibrium as they expected.

*What it means for prices and markets.* Funds that have borrowed may hold only so many risky assets for each unit of their own money. When a price falls, they must sell, and the sales push the price down further. Suppose that the sales stop and each fund wants to hold more again. Each one looks at what the other holds, moves up a little, and the other follows. The price rises with every step. One would expect this to go on until nobody wants to change. The theorem says that it need not: the steps can become smaller and smaller and lead to a state in which each fund, once there, would at once want to keep everything. In the example both funds would be better off at the top, and the top is an equilibrium too, but the steps never lead there. So a low price after a fire sale can last although every fund answers the others as well as it can. The model is a game of one period with made-up figures. It does not say how often this happens.

*An example with invented figures.* Two funds hold half of a security each. Each also has other risky assets worth $1$ and debts of $0.69$, and a seller bears half of the fall in price. The price is $1$ if nothing is sold. Risky assets may be at most twice the fund's own money. Each fund starts with $87$ percent of its holding kept and $13$ percent sold, and the price is $0.636$. The first fund's best answer is to keep $88$ percent. The second then keeps $88.67$ percent, the first $89.11$, the second $89.41$, and so on. The shares rise towards $90$ percent and the price towards $0.66$, and neither gets there. If both did keep $90$ percent, each would do best to keep all. If both keep all, the price is $1$, no fund wants to change, and each has $0.81$ of its own money instead of $0.6485$.

*The exact theorem.* Agent $i$ holds the share $x_{ij}$ of asset $j$ and keeps the part $y_i$ of all its holdings, with $y_i$ from $0$ to $1$. The price $p_j$ of asset $j$ is a continuous, strictly increasing function of the amount not sold, with price $0$ when all is sold, and $p_j(1)$ is the price before any sale. Write $p_j(y)$ for the price after the sales. With other assets $a_i^I\gt 0$ and debts $l_i\ge 0$, the risky assets, the money from sales and the own money of agent $i$ are

$$
a_i=a_i^I+y_i\sum_j x_{ij}p_j(y),\qquad \Delta_i=(1-y_i)\sum_j x_{ij}((1-\alpha)p_j(1)+\alpha p_j(y)),\qquad e_i=a_i+\Delta_i-l_i
$$

The number $\alpha$ says how much of the fall in price the seller bears. An agent who keeps anything must have $e_i\gt 0$ and $a_i/e_i\le\lambda$, where $\lambda\gt 1$ is the limit set by the rules. Among the allowed choices the agent takes the one with the highest $e_i$, and the largest $y_i$ if several are equally good. This is the best response.

There is a game of this kind with two agents and $\alpha=1$, and there is one with two agents, $\alpha=1/2$ and a convex price, such that in each of them:

- the best response of each agent is not continuous from below: along some rising sequence of states it does not tend to the best response at the limit;
- there is a start at which both agents want to increase their share, from which the agents, moving in turn and each time to their best response, come ever closer to a state that is not a Nash equilibrium.

*Remarks.* The conjecture asks for the existence of such games, so one $\alpha$ between $0$ and $1$ is enough. Other values are not treated. The game with $\alpha=1$ has a price that rises but is not convex, and there the price before any sale is $6/5$. The example above is the game with $\alpha=1/2$.

*Lean.* The file is [Main.lean](proofs/open-problems-solved/fire-sale/Main.lean), and the theorem to read is `FireSale.fire_sale_conjecture`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/fire-sale/Main.lean`. Lean checks both games and both statements about each of them, from the definitions above. The figures of the example, and that keeping all is an equilibrium, are not in the Lean file: they were computed in exact fractions over 3,001 possible shares.

*Known before.* The model, the results for best responses from above, and the conjecture are the work of the authors. In their own Example 1, with $\alpha=1$, the best response already jumps in this way, by our check. That example does not show steps that miss the equilibrium, and not the convex case. Besting, Hoefer and Huth ([arXiv 2602.16387](https://arxiv.org/abs/2602.16387), 2026) say for another model, clearing with costs of default, that going up step by step can fail when a rising map is not continuous from below.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read versions 1 and 3 of the paper, four works that treat or cite it, and the lists of later works of some of the authors, and searched Zenodo, Crossref and the web by title, authors and topic. We found no earlier solution. Not everything was open to us: the conference print and one citing paper (Debt Transfers in Financial Networks, 2023) did not load, OpenAlex, dblp and the search of arXiv gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](proofs/open-problems-solved/fire-sale/PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

## Problem 4: Waiting longer before adjusting a bet never helps growth

*Who asked.* Chung-Han Hsieh, B. Ross Barmish and John A. Gubner, At What Frequency Should the Kelly Bettor Bet?, American Control Conference 2018, pages 5485 to 5490. We read [arXiv 1801.06737](https://arxiv.org/abs/1801.06737), version 2 of 21 August 2018, Section V:

"Conjecture 1: The optimal expected logarithmic growth $g_n^{\ast}$ is non-increasing in $n$; i.e., for all $n\ge 1$, $g_n^{\ast}\ge g_{n+1}^{\ast}$."

The conference print was not open to us.

*The answer.* Yes: the best growth per round with $n+1$ rounds between adjustments is never above the one with $n$ rounds.

*What it means for prices and markets.* Somebody who knows better than the price can make money grow by betting on it. They choose what share of the money to stake, and then let gains and losses run until they next adjust the stake. How much is lost by looking only every second week, or every third? The authors had shown that no waiting time beats adjusting in every round. That leaves open whether, say, five rounds could be better than four. The answer is no: each further round of waiting costs growth, or at best costs nothing. So those who can seldom adjust, because they are slow or because trading is stopped, cannot reach a higher growth than those with the same knowledge who may adjust one round sooner. The theorem leaves out the costs of trading, which speak for waiting, and it needs rounds that are alike and independent.

*An example with invented figures.* A bet doubles the stake with chance $3/5$ and loses it with chance $2/5$. A bettor stakes a share of the money once and lets it run for $n$ rounds. The table gives the best share and the growth per round that it brings.

| Rounds between adjustments | Best share to stake | Growth per round |
|---|---|---|
| 1 | 20 percent | 2.01 percent |
| 2 | 14.7 percent | 1.49 percent |
| 3 | 10.4 percent | 1.07 percent |
| 5 | 4.8 percent | 0.51 percent |
| 10 | 0.5 percent | 0.06 percent |

(Growth is the mean of the natural logarithm of the wealth, per round.)

*The exact theorem.* Let the returns $X(0),X(1),\ldots$ be independent with the same distribution, and let $-1\le X_{\min}\le X(k)\le X_{\max}$ for some numbers $X_{\min}$ and $X_{\max}$. Over $n$ rounds one unit staked returns

$$
X_n=(1+X(0))(1+X(1))\cdots(1+X(n-1))-1
$$

beyond itself. For a share $K$ from $0$ to $1$ let $g_n(K)$ be the mean of $\log(1+KX_n)$ divided by $n$, where the logarithm of zero counts as minus infinity, and let $g_n^{\ast}$ be the highest $g_n(K)$ over all $K$ from $0$ to $1$. Then for every $n\ge 1$

$$
g_n^{\ast}\ge g_{n+1}^{\ast}
$$

The authors also assume that both gains and losses can occur and that the mean of $X(k)$ is above zero. The theorem does not need this. The theorem does not say when the two sides are equal.

*Why.* Take the best share for $n$ rounds. In $n+1$ rounds, leave out each round once and look at the wealth that this share brings over the other $n$. From these $n+1$ numbers one can build a yardstick for the longer time. An inequality of Loomis and Whitney (1949), about functions that each leave out one variable, shows that no share does better over $n+1$ rounds than the yardstick allows.

*Lean.* The file is [Main.lean](proofs/open-problems-solved/betting-frequency/Main.lean), and the theorem to read is `BetFreq.conjecture_one`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/betting-frequency/Main.lean`. Lean checks the whole conjecture. It writes $g_n^{\ast}$ as a least upper bound where the paper says maximum. That the two are the same number is shown on paper, and `BetFreq.conjecture_one_attained` gives the statement for a share that reaches the maximum. The figures of the example are not in the Lean file.

*Known before.* The authors proved the comparison with one round, $g_n^{\ast}\le g_1^{\ast}$, for one bet (2019, and the thesis of Hsieh). For several assets this comparison is Conjecture 4.1 of Hsieh ([arXiv 2103.04898](https://arxiv.org/abs/2103.04898)). It follows from a theorem of Algoet and Cover (*Annals of Probability* 16, 1988, page 877), so we do not count it as a problem solved here, although it is in our Lean file too. Kuhn and Luenberger (*Quantitative Finance*, 2010) study how often to adjust when prices move in continuous time. The paper has also a Conjecture 2, on when the growth is the same for all $n$. We do not treat it. A record on Zenodo, since removed, claimed it.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read later papers of the authors and the thesis of Hsieh, looked through the lists of works that cite five of the papers (Semantic Scholar, by title), and searched arXiv, Zenodo and the web by title, authors and topic, also for the words holding period and rebalancing. We found no earlier solution. Not everything was open to us: the prints of the conference and of *Automatica* (2023), papers by Das and others (2014, 2015), the book of Cover and Thomas and a tutorial of 2024 were not opened, OpenAlex gave no answers on that day, and Google Scholar was not used. The older literature on holding periods is large, and we looked at a part of it only.

*The proof.* It is written out for people in [PROOF.md](proofs/open-problems-solved/betting-frequency/PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

## Problem 5: A market maker whose rule has no concave formula

*Who asked.* Rafael Frongillo, Maneesha Papireddygari and Bo Waggoner, An Axiomatic Characterization of CFMMs and Equivalence to Prediction Markets, ITCS 2024, LIPIcs 287, article 51. We read [arXiv 2302.00196](https://arxiv.org/abs/2302.00196), version 2 of 6 April 2023, page 7:

"As the potential functions in Proposition 1 are concave rather than continuous and quasiconcave, a weaker condition, one might ask whether this weaker condition is necessary in Theorem 1. We conjecture that the answer is yes, in the sense that there are CFMMs with continuous, quasiconcave potential functions which cannot be “concavified” by any monotone transformation; see e.g. Connell and Rasmusen $[2017]$, Fenchel $[1953]$."

*The answer.* Yes: there is such a market maker for every number of assets from two on.

*What it means for prices and markets.* On many exchanges a program sets the prices. It holds a stock of several assets and accepts every trade that leaves one number unchanged. This number is computed from the stock by a formula, the potential. The paper shows which rules can come from such a formula, and links these market makers to prediction markets, where prices are read as chances. For one given starting stock the formula can be chosen concave. (Concave means here that a mix of two stocks is never worth less than the mix of their values.) The question was whether one can always have one concave formula for all stocks at once. One cannot. So a tool that needs a concave formula covers one starting stock at a time, and does not cover every sensible market maker as a whole. The theorem says nothing against the market makers in use today: the example is made for the purpose.

*An example.* Take two assets with stocks $x$ and $y$, which may be negative (the program then owes the asset), and the potential $\min(2x+y,(x+y)^3)$. At the stock $(10,-9)$ the potential is $1$. The program accepts to give $11$ of the first asset for $12$ of the second, since the potential at $(-1,3)$ is $1$ again. Along the stocks $(10,t-10)$ the potential near $t=0$ is $t^3$, and along $(u-2,4-u)$ it is $u$. A concave formula for the same rule would have to rise at a finite rate along the one line and without limit along the other, at the same level.

*The exact theorem.* Let there be $n\ge 2$ assets, and let the stock be $q=(q_1,\ldots,q_n)$, any numbers. A market maker with potential $\varphi$ accepts the trade $r$ at the stock $q$ if $\varphi(q+r)=\varphi(q)$. There is a potential $\varphi$ that is increasing (more of one asset and less of none gives a higher value), continuous and quasiconcave (the stocks with value at least $c$ form a convex set, for every $c$), such that

- $g(\varphi(q))$ is not concave in $q$ for any strictly increasing function $g$;
- no increasing potential that accepts the same trades as $\varphi$ at every stock is concave.

One such potential is

$$
\varphi(q)=\min(q_1+Q,\thinspace Q^3),\qquad Q=q_1+\cdots+q_n
$$

*One reading.* We read "monotone transformation" as strictly increasing. A transformation that is flat in places can make this $\varphi$ concave, for instance $\min(\varphi,0)$, but it is no longer a potential of the same market maker.

*Lean.* The file is [Main.lean](proofs/open-problems-solved/market-maker/Main.lean), and the theorem to read is `CFMM.exists_not_concavifiable`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/market-maker/Main.lean`. Lean checks the whole theorem above. It does not cover the four rules of behaviour by which the paper describes these market makers. That a market maker with such a potential obeys them is Theorem 1 of the paper.

*Known before.* That a quasiconcave function need not become concave by a change of scale is old. Fenchel (1953) gave an example, $y+\sqrt{x+y^2}$, which we know from Connell and Rasmusen, Concavifying the Quasiconcave (*Journal of Convex Analysis* 24(4), 2017). It is defined on a part of the plane only, while a market maker of the paper needs a potential that is increasing on the whole space. Arrow and Enthoven (1961) and Kannai (1977) also treat the question for preferences. The authors of the conjecture point to Fenchel and to Connell and Rasmusen themselves.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They checked that the published version keeps the conjecture, looked through 32 works that cite the paper (Semantic Scholar) by title and searched twelve papers in full text by words, and searched Zenodo and the web by title, authors and topic. We found no earlier solution for market makers. Whether an older text on preferences already has an increasing example on the whole space we cannot exclude: Fenchel (1953), Arrow and Enthoven (1961) and Kannai (1977) were not open to us. OpenAlex gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](proofs/open-problems-solved/market-maker/PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

## Problem 6: No cost of trading always stops sellers from buying back

*Who asked.* Akash Deep and Svetlozar T. Rachev, The critical transaction cost in market impact games: a proof for convex decay kernels, and counterexamples, [arXiv 2612.01403](https://arxiv.org/abs/2612.01403), version 1 of 1 December 2026, page 20:

"Question 4.3. Let n = 2 and γ = 0. Let $G:[0,\infty)\to[0,\infty)$ be nonincreasing and nonconstant, with $t\mapsto G(|t|)$ strictly positive definite and with right derivative $G^{\prime}(0+)=0$. Is it true that for every θ ≥ 0 there is a time grid on which v has a negative component?"

*The answer.* Yes, and for every number of traders from two on.

*What it means for prices and markets.* Several large traders must each sell the same amount of a stock by the same date. Each sale pushes the price down, and the push then fades. In such games it can pay a seller to buy back for a while, only because the others are there. Then the same shares go back and forth between the sellers. A cost on each trade is meant to stop this. For a push that fades fast at first and slowly later, the authors prove that a certain cost is enough on every calendar of trading dates, if all have the same amount to sell. We show the other side: if the push hardly fades in the first moment, no cost is enough for all calendars. However high it is, there are dates at which a seller buys back. So the way the push fades in the first moments can by itself decide that no tax on trades rules this out. The dates in the proof are chosen for each cost, with many of them very close together. Nothing is claimed about one fixed calendar, about dates at equal distances (the numbers in Table 3 of the paper are for those), or about real markets, and the amounts bought back can be very small.

*An example with invented figures.* Two traders sell equal amounts, and the push of a trade fades as $G(u)=1/(1+u^2)$. If the push faded in a convex way from the same height, a cost of $\theta=1/4$ would be enough. Take four times that, $\theta=1$, and $19$ dates: $17$ very close together, one a hundredth of a unit of time later and one a unit of time after the $17$. On the last date but one each trader buys back about $0.04$ percent of what they must sell. With $\theta=1/4$ and five dates it is $0.43$ percent.

*The exact theorem.* The trading dates are $t_0\lt t_1\lt\cdots\lt t_N$ with $t_0\ge 0$. A trade of one unit pushes the price by $G(u)$ after the time $u$, and $\theta\ge 0$ is the cost of trading, which grows with the square of the trade. There are $n$ traders without fear of risk who each hold the same amount and must sell it all. In the equilibrium of Luo and Schied (2019) each of them trades a multiple of one vector $v$, whose parts, one for each date, add up to $1$. It is a positive multiple of the solution $x$ of $Ax=1$ (every row gives $1$), where $A$ has the entries

$$
A_{ii}=\frac{n+1}{2}G(0)+2\theta,\qquad A_{ij}=G(t_j-t_i)\quad(i\lt j),\qquad A_{ij}=n\thinspace G(t_i-t_j)\quad(i\gt j)
$$

A part of $v$ below zero means that sellers buy at that date. Let $G$ be nowhere below zero, never rising and not constant for $u\ge 0$, let $G(|t|)$ be strictly positive definite, and let its slope at $0$ from the right be $0$. Then for every $n\ge 2$ and every $\theta\ge 0$ there are dates $t_0\lt\cdots\lt t_N$ for which $v$ has a part below zero.

(Strictly positive definite means that $\sum_{i,j}c_ic_jG(|s_i-s_j|)\gt 0$ for all different times $s_i$ and all numbers $c_i$ that are not all zero.)

*Why.* Suppose that nobody ever buys back. Put many dates very close together. The trades there then fall quickly from date to date, so that the last one is as small as we like. Add one date shortly after and one much later. Because the push hardly fades at first, the date shortly after gives almost no reason to trade. Comparing it with the date before it then forces the trade at the late date to be close to nothing. But the late date must carry a trade of some size. This is a contradiction.

*Lean.* The file is [Main.lean](proofs/open-problems-solved/flat-impact/Main.lean), and the theorem to read is `flat_kernel_negative_trade`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/flat-impact/Main.lean`. Lean checks the whole theorem for the vector $v$ given by the matrix above. That $v$ describes the equilibrium is taken from Luo and Schied and from the paper, and is not in the Lean file. The figures of the example were computed with 60 digits and are not in the Lean file.

*Known before.* The question, the vector and numerical signs of the answer (Table 3) are the work of Deep and Rachev. The game is that of Schied and Zhang (2019) and Luo and Schied (2019). For convex $G$, Deep and Rachev, Wu and Peng, and Coad (all December 2026) prove that the cost $(n-1)G(0)/4$ is enough on every grid. For $1/(1+u^2)$ and other kernels that are not convex, cases with buying back at the cost $1/4$ are known from Deep and Rachev, from Wu and Peng and from Coad. For one trader without a cost of trading, Alfonsi, Schied and Slynko (2012) showed that a lack of convexity near zero leads to trades of both signs, as Deep and Rachev report.

*How we searched.* Two searches were made on 26 December 2026. They read version 1 of the paper, the only one, and the code of its authors, the papers of Wu and Peng and of Coad on Zenodo in full, and a public list of open problems that also names this question, and searched the web by title, authors and topic. We found no earlier solution. Not everything was open to us: SSRN did not let us in, the search of arXiv, Semantic Scholar and OpenAlex gave no answers on that day, older papers were seen by their summaries only, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](proofs/open-problems-solved/flat-impact/PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

## Problem 7: A shortcut for the best use of attention is not always exact

*Who asked.* Takashi Tanaka, Vrushabh Zinage, Valery Ugrinovskii and Mikael Skoglund, Continuous-Time Channel Gain Control for Minimum-Information Kalman-Bucy Filtering, *IEEE Transactions on Automatic Control* 69(10), 2024, pages 7255 to 7262. We read [arXiv 2202.02880](https://arxiv.org/abs/2202.02880), version 1, the only one there. In the list of future work on page 11 it says:

"It remains to find a formal proof of, or a counterexample to disprove, the exactness of the SDP relaxation presented in Theorem 5."

And on page 9: "Currently, it is not known to us whether the convex relaxation is always exact." The journal print was not open to us, and we do not know whether it keeps these words.

*The answer.* The relaxation is not always exact: there is a counterexample with two moving values.

*What it means for prices and markets.* Somebody follows several values that move by chance, for instance the worth of two firms. They choose how closely to watch each value and each mix of them, up to a limit. Watching more closely makes the errors smaller but takes more information, and information has a cost. What is the best way to spread the attention? The exact problem has a condition that makes it slow to solve. The usual shortcut leaves this condition out, and the rest can be solved quickly by standard programs. In all the experiments of the authors the shortcut gave the true answer. We show a case in which it does not: the cost that it names is lower than what any fixed way of watching reaches. So a cost computed in this way is safe as a lower limit, but it need not be reached. In our case the difference is small, about $0.03$ percent. The model has no traders and no prices in it.

*The exact theorem.* The values move by $dx=Ax\thinspace dt+B\thinspace dW$, where $A$ is an $n$ by $n$ matrix that draws them back to zero (Hurwitz: all its eigenvalues have a real part below zero), $B$ is an $n$ by $n$ matrix that can be inverted, and $W$ is steady normal chance. The number $\alpha\gt 0$ is the weight of information and $\gamma\gt 0$ the limit on how closely one can watch. The shortcut of Theorem 5 of the paper is to choose symmetric matrices $X\ge 0$ and $Y\ge 0$ so that

$$
\mathrm{tr}\thinspace X+\alpha\thinspace\mathrm{tr}\thinspace(B^{\mathrm{T}}YB)+2\alpha\thinspace\mathrm{tr}\thinspace A
$$

is least, where $\mathrm{tr}$ is the sum of the numbers on the diagonal, $\mathrm{T}$ turns rows into columns, and three conditions hold:

- $AX+XA^{\mathrm{T}}+BB^{\mathrm{T}}\ge 0$;
- the matrix with the blocks $YA+A^{\mathrm{T}}Y-\gamma I$ and $YB$ in the upper row and $B^{\mathrm{T}}Y$ and $-I$ in the lower row is $\le 0$;
- the matrix with the blocks $X$ and $I$ in the upper row and $I$ and $Y$ in the lower row is $\ge 0$.

The true problem asks besides that this last matrix has rank $n$, which says that $Y$ is the inverse of $X$. The shortcut is exact if one of its best solutions has this rank. It is not always so. Take $n=2$, $\alpha=450/4129$, $\gamma=2$, the matrix $A$ with the rows $(-45,\thinspace 60)$ and $(800/3,\thinspace -450)$, and the matrix $B$ with the rows $(30,\thinspace 0)$ and $(-2455/9,\thinspace 5\sqrt{263}/9)$. Then the least value of the shortcut is

$$
\frac{338520}{4129}=81.98595\ldots
$$

and every pair $X,Y$ that meets the three conditions and the rank condition has a value higher by at least $1/100000$.

*What we computed.* The best value with the rank condition is about $82.0115$, so the true difference is about $0.026$. This was found by a program and is not proved. In a random search of about $7{,}600$ cases with two values, about $22$ showed a difference. For which $A$, $B$, $\alpha$ and $\gamma$ the shortcut is exact is another question, and we do not answer it.

*Lean.* The file is [Main.lean](proofs/open-problems-solved/relaxation/Main.lean), and the theorem to read is `SdpExactness.counterexample`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/relaxation/Main.lean`. A second theorem in the file, `SdpExactness.relaxation_not_always_exact`, says in one line that the shortcut is not exact for all data. Lean checks the whole statement about the matrices. It does not cover the step from watching to matrices, which is Theorem 5 of the paper: by it, the value with the rank condition is the least cost of any fixed way of watching.

*Known before.* The problem, the shortcut and Theorem 5 are the work of the authors. They show that the shortcut is exact for one value. In their experiments with fifteen values they saw no difference. The proof rests on duality for such programs, which is standard.

*How we searched.* Two searches were made on 26 December 2026. They looked for later versions of the paper and later work of its authors, went through seven works that cite the paper (Semantic Scholar), searched five papers in full text by words, and searched Zenodo, a public list of open problems and the web by title, authors and topic. We found no earlier solution. Not everything was open to us: the journal print, which may say more, the thesis of V. Zinage, of which we saw only the summary, and up to three further citing works, which OpenAlex counts but did not show on that day.

*The proof.* It is written out for people in [PROOF.md](proofs/open-problems-solved/relaxation/PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. It also followed the last part of the proof on paper, which gives the size of the difference. No human referee has examined it.

## Problem 8: The least information that it takes to follow a moving value

*Who asked.* Takashi Tanaka, Mikael Skoglund and Valery Ugrinovskii, Optimal Sensor Design and Zero-Delay Source Coding for Continuous-Time Vector Gauss-Markov Processes, [arXiv 1709.03026](https://arxiv.org/abs/1709.03026), version 1, 2017, Section IV, page 5:

"Nevertheless, guided by the analogy with the corresponding discrete-time results in ..., we conjecture that the inequality in (22) is actually the exact equality: Conjecture 1: $R^{\ast}(D)=R(D)$, $\forall D\gt 0$."

(Where the dots stand, the paper gives the numbers of two works in its list. The inequality has the number (21) in that version; it says that $R^{\ast}(D)$ is at most $R(D)$.) The version in the proceedings of the 56th IEEE Conference on Decision and Control (2017) could not be read. Whether the conjecture stands there in the same words we do not know.

*The answer.* Conjecture 1, as printed in arXiv 1709.03026v1, is true: no way of watching, however it uses the past of the values, needs less information than the best linear one.

*What it means for prices and markets.* A price can follow a value only as well as information about the value comes in. Somebody who pays for information, or can attend to only so much of it, will ask what the cheapest way is to stay within a given error. One could hope that a cunning way of looking, which changes with what the value has done before, does better than a plain measurement with steady noise. The answer says that in the long run it does not, if the value moves by normal chance and errors count by their square. So a simple rule gives the least information that a given error costs, for everybody who must follow such values, however they do it. The model has no traders in it: what a market does with the information is another question.

*An example with invented figures.* Two values move by chance, each apart from the other and without a trend. In one day the first moves by about $1$ and the second by about $3$ (standard deviations). Somebody wants the two mean squared errors to add up to no more than $4$. The least information for this is $2$ nats a day, about $2.89$ bits. The best linear sensor reaches it with a mean squared error of $1$ for the calm value and $3$ for the lively one. With an error of $2$ for each, the best sensor needs $2.5$ nats a day. If the sum of the errors is to be $2$ instead of $4$, the least is $4$ nats a day, twice as much. The theorem says that no way of watching that looks at the two values and uses their past in some other manner gets below these figures in the long run.

*The exact theorem.* Let the values be the vector $X_t$ of $n$ numbers, with $X_0=0$ and

$$
dX_t=AX_t\thinspace dt+B\thinspace dW_t
$$

where $W$ is a Wiener process (steady normal chance), $A$ and $B$ are $n\times n$ matrices, and the pair $(A,B)$ is controllable, that is, chance reaches every direction. $A$ may be unstable and $B$ singular. The observer has a second Wiener process $V$, independent of $W$, as noise of its own. The record $Y$ may be any process of the form

$$
Y_t=Y_0+\int_0^t M_s\thinspace ds+\int_0^t N_s\thinspace dV_s
$$

where $M_s$ and $N_s$ may depend in any way on the values $X$ up to the time $s$, and the integrals exist. The estimate $\hat{X}_t$ is the mean of $X_t$ given the record up to $t$. The rate of information and the error are

$$
\limsup_{T\to\infty}\frac{1}{T}\thinspace I(X_0^T;\hat{X}_0^T)\qquad\text{and}\qquad\limsup_{T\to\infty}\frac{1}{T}\int_0^T E|X_t-\hat{X}_t|^2\thinspace dt
$$

where $I$ is the information, in nats, that the path of the estimate has about the path of the values up to $T$. Let $R^{\ast}(D)$ be the greatest lower bound of the rate over all such records with an error of at most $D$. Let $R(D)$ be the same over the linear sensors only, $dY_t=CX_t\thinspace dt+dV_t$ with $Y_0=0$, where $C$ is a matrix for which $(A,C)$ is detectable (some matrix $L$ makes $A+LC$ stable). Then

$$
R^{\ast}(D)=R(D)\quad\text{for every }D\gt 0
$$

and both are finite and equal to the infimum (the greatest lower bound) of

$$
\mathrm{tr}\thinspace A+\frac{1}{2}\mathrm{tr}\thinspace (P^{-1}BB^{\mathrm{T}})
$$

over all symmetric $P\gt 0$ with $AP+PA^{\mathrm{T}}+BB^{\mathrm{T}}\ge 0$ and $\mathrm{tr}\thinspace P\le D$. Here $\mathrm{tr}$ is the sum of the numbers on the diagonal, and $\mathrm{T}$ turns rows into columns. This last formula for $R(D)$ is Theorem 2 of the paper. Information is counted in nats. For a single record the rate may be infinite. Where the paper writes a minimum over the records, the definition here has the infimum. It is reached: for every $D\gt 0$ one linear sensor, with $(A,C)$ detectable and an error of at most $D$, has a rate equal to both $R(D)$ and $R^{\ast}(D)$.

*Two readings.* $Y_0$ is taken to be known at time $0$, before the values move. The paper does not say this. Without it the record could know the future. With $Y_0=0$ there are fewer records, but the linear sensors are still among them, so the equality holds there too. As in the paper, $M$ and $N$ depend on the past of the values. The Lean theorem does not speak of a record that also depends on its own past. The proof on paper covers that case as well.

*Lean.* The theorem to read is `TSU.conjecture1` in [TSU/Main.lean](proofs/open-problems-solved/tanaka-conjecture/TSU/Main.lean). What it claims stands in one file of definitions, [TSU/Statement.lean](proofs/open-problems-solved/tanaka-conjecture/TSU/Statement.lean), and it has no assumption besides the setting above. That one linear sensor reaches both bounds is `TSU.min_attained` in [TSU/Min.lean](proofs/open-problems-solved/tanaka-conjecture/TSU/Min.lean). Lean 4.36.0 accepts all 39 files, built from nothing on 26 December 2026, and nanoda, a separate program that checks proofs written for Lean, accepts both theorems. They have no gap (no `sorry`) and no axiom of their own: Lean names only propext, Classical.choice and Quot.sound. The files use Mathlib, the public library of mathematics for Lean, which was taken ready-made and not built again. To run them: `lake exe cache get` in the folder `proofs/lean`, then, in the folder of these files, `bash rebuild.sh ../../lean/.lake/packages`. Or, in the folder of these files alone: `lake exe cache get`, then `lake build`. That way needs about 7.4 GB of disk besides the cache of the download, and more than 9 minutes the first time. Lean also checks that both rates are equal to the formula above (`TSU.R_eq_value`), so Theorem 2 of the paper is not taken on trust. Not in Lean: that a probability space with two independent Wiener processes exists, which is well known, and the figures of the example.

*Known before.* Gorbunov and Pinsker (*Problems of Information Transmission* 10(2), 1974) proved in Theorem 1 that on a finite span of time normal schemes are enough, in any number of dimensions. They also gave the rate for a single value (Examples 4 and 5). We did not find in their paper the formula above for several values, nor in their four later papers on the subject (1987 to 1991), which treat single values. The formula, for linear sensors only, is in the paper of 2017 and in a working paper of Miao (2019). In discrete time, for values seen step by step, the statement was proved by Tanaka, Kim, Parrilo and Mitter (*IEEE Transactions on Automatic Control* 62(4), 2017; [arXiv 1411.7632](https://arxiv.org/abs/1411.7632)). The conjecture can also be derived from their theorem by watching at shorter and shorter steps. Cuvelier, Ogden and Tanaka ([arXiv 2309.06504](https://arxiv.org/abs/2309.06504)) bound the rate for values seen at fixed steps when $A$ is stable (Lemma 5). Nakahira, Xiao, Kostina and Doyle ([arXiv 2510.21612](https://arxiv.org/abs/2510.21612)) treat a single value over all policies, and write in their introduction that the function for both discrete and continuous time was derived by Gorbunov and Pinsker. Our proof uses none of these theorems. Its tool, a normal guess of the values from the estimate put into the inequality of Gibbs, is standard.

*How we searched.* Two searches were made on 26 December 2026, one in later work and one in older work in English, Russian and other languages. They went through the works that cite the paper (ten in Semantic Scholar), the works that cite the discrete-time theorem, by title, and web searches by title, authors and topic. We found no earlier solution. Some places where one could stand were closed to us: the journal versions of two later papers by the same circle (arXiv 2202.02880 and 2309.06504, both read in part as preprints), the theses of T. Cuvelier and V. Zinage, and several older papers on filtering, among them Zakai and Ziv (1972), Galdos (1979, 1981) and Bucy (1982). OpenAlex gave no lists of citing works on that day, and Google Scholar was not used.

*The proof.* The Lean files contain all of it. The main half, that no record does better, is also written out for people in [PROOF.md](proofs/open-problems-solved/tanaka-conjecture/PROOF.md). There the other half is taken from the paper. An AI session that had no part in the solution read that proof step by step, and another held the formal statement against the printed words. No human referee has examined it.
