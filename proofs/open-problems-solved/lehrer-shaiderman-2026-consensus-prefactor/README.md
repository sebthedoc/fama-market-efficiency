# How long the rounds of listening may grow before agreement can fail

How slowly may people listen to each other and still come to agree? The exact critical prefactor

*Who asked.* Ehud Lehrer and Dimitry Shaiderman, The Logarithmic Threshold for Consensus Under Expanding Communication Epochs, [arXiv 2612.23907](https://arxiv.org/abs/2612.23907), version 1 of 15 December 2026, Section 6, item 1, pages 14 and 15:

"Determining the exact worst-case critical prefactor over all networks satisfying Assumption 1 remains open."

Each of $n$ agents holds an opinion, a number. At every step each takes a weighted average of their own opinion and those of the agents they hear. Every weight in use, also the one on the own opinion, is at least $\eta$. Who hears whom changes from step to step. Time is cut into rounds, called epochs, and in each one news can travel from everybody to everybody, directly or through others. If all rounds are short, all opinions come together. If the rounds grow longer, they need not. The paper shows that the border lies at a length of a constant times $\log k$ for round $k$, and gives two bounds for the constant. They ask for its exact value.

*The answer.* For every $n\ge3$ and every $\eta$ in $(0,\frac{1}{2}]$ it is

$$
c^{\ast}=\frac{1}{\lfloor(n-1)/2\rfloor\log(1/\eta)},
$$

where $\lfloor\cdot\rfloor$ means rounding down and $\log$ is the natural logarithm. If the lengths grow with a smaller constant, all opinions always come together. For every larger constant there is a network in which they do not.

*What it means for prices and markets.* Traders who listen to each other may still differ for ever about what an asset is worth, even though news from each of them reaches all others again and again. It is enough that contact between two groups becomes slowly rarer. Each group settles its own view between two contacts, and what comes through from the other side shrinks each time. The formula says how rare is too rare. The more traders there are, the less growth is safe in the worst case. The result is about averaging of opinions and not about traders who draw the best conclusion from what they hear.

*An example with invented figures.* Five traders value a paper, and every weight is at least one half. Then $c^{\ast}=0.721$. If round $k$ takes at most $0.70\log k$ days and a fixed number of days more, they always come to agree. If it takes $0.75\log k$ days and a fixed number more, they may never do so. For round $1000$ the difference is small: $4.8$ against $5.2$ days.

We ran the network of the proof with the constant $1$. Three traders start at $100$ euros and two at $0$ euros. The first rounds have $14$ steps and the last ones $17$. After $20000$ rounds the first trader still says more than $99.99$ euros and the fifth less than $0.01$ euros.

*The exact theorem.* Let $n\ge3$ and $0\lt\eta\le\frac{1}{2}$, and let $\Delta_k$ be the length of epoch $k$. Assumption 1 of the paper says that each weight on the own opinion is at least $\eta$, that each positive weight is at least $\eta$, and that the links of each epoch together connect every agent to every other.

- Let $c\lt c^{\ast}$. For every network under Assumption 1 with $\Delta_k\le c\log k+\beta$ for some $\beta$ and all $k$, all opinions tend to a common limit, from every start.
- Let $\rho\gt c^{\ast}$. There are a network under Assumption 1 and a $\beta$ with $\rho\log k\le\Delta_k\le\rho\log k+\beta$ for all $k$, and a start from which the opinions have no common limit.

For odd $n$ the first statement also holds for $c=c^{\ast}$.

*What it does not say.* For even $n$ it stays open what happens exactly at $c=c^{\ast}$. The value is for the worst network; most networks may do better. The paper's second question, where the links of an epoch need only contain a tree from one agent to all others, is not touched.

*Lean.* The file is [Whole.lean](Whole.lean), and the theorem to read is `critical_prefactor`; `consensus_at_critical_odd` is the case of equality for odd $n$. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/lehrer-shaiderman-2026-consensus-prefactor/Whole.lean`. The averaging, Assumption 1 and agreement are defined in the file as in the paper, for opinions that are numbers.

*Known before.* The model, the logarithmic threshold and the two bounds are the work of Lehrer and Shaiderman. The first statement for odd $n$ is not new in substance. It follows in a few lines from a lemma of Cao, Morse and Anderson (2008), which we read as Proposition 9 of the open draft of 2006. Conditions of the same form with smaller constants are in Lorenz (2011), a paper withdrawn because of other statements in it, and in Olshevsky, Paschalidis and Spiridonoff (2018). An agent who goes back and forth between two groups is an idea of Moreau (2005). New are the networks without agreement down to $c^{\ast}$, the first statement for even $n$, and so the exact value.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at Crossref, Semantic Scholar and OpenCitations, which list no work that cites it, at Zenodo, at older works on averaging in changing networks and at the web by subject. We found no earlier answer to the whole question. OpenAlex was not read, and the printed texts of Cao, Morse and Anderson and of Moreau were not opened. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
