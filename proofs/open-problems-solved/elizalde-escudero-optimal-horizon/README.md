# An honest trader's chance against an insider is the same for every horizon

Is there a best length of time for an honest trader to beat an insider?

*Who asked.* Mauricio Elizalde and Carlos Escudero, Short Communication: Chances for the Honest in Honest versus Insider Trading, SIAM Journal on Financial Mathematics 13(2), 2022, SC39 to SC52 ([10.1137/21m1439547](https://doi.org/10.1137/21m1439547)). We quote the version [arXiv:2106.10033v2](https://arxiv.org/abs/2106.10033v2). At the end of Section 5, on page 10, they write:

"Of course, this is just the behavior of the lower bound we have explicitly computed in the previous section. We leave as an open question whether or not there exists such an optimal time interval for the victory of the honest over the insider trader."

Two investors trade the same share. The *honest trader* knows only the past. The *insider* also knows where the random part of the price will stand at a later date $T$, the *horizon*. Both have logarithmic utility and follow the portfolio that is best for them. On average the insider does better. But the authors show that at any time $t$ before $T$ the honest trader is ahead with a positive chance. They give a lower bound for this chance. If $t$ is a fixed share of $T$, for example one half, their bound first rises with $T$ and then falls, so it has a best horizon. They ask whether the chance itself has one.

*The answer.* No. Every horizon does equally well. For a fixed share $f=\frac{t}{T}$ the chance is the same whether the horizon is a month or ten years. The maximum that the paper found belongs to the lower bound and not to the chance. The chance depends on $f$ alone. It falls as $f$ grows, and it is always below one half. One thing is taken from the paper: the formula on page 5 for the difference between the two log wealths. We start from it.

*What it means for prices and markets.* The question is about trading a share with secret knowledge of its later price. In this model the insider's advantage does not come from having a long time to use the secret. It comes from how near the date is at which the secret becomes known to all. Far from that date the knowledge says little about the next price moves, and the honest trader is ahead almost half of the time. Near that date it says nearly everything. The insider can still fall behind on the way, if the price first runs far in the wrong direction. The two investors are taken to be too small to move the price, so nothing is said about how the secret enters the price.

*An example with invented figures.* A share costs $100$ euros. It is expected to rise by $4$ percent a year, its volatility is $20$ percent, and the interest rate is zero. Each trader starts with $10000$ euros. The best plan of the honest trader is then to hold everything in the share. The insider knows that the share will stand at $102.02$ euros in a year.

Suppose that after half a year the price is $116.18$ euros. The honest trader has $11618$ euros. The insider knew that the price had to come down again, bet against it too early and has about $10066$ euros. So the honest trader is ahead at that time. The chance of being ahead after half of the horizon is $20.8$ percent. It is the same after five years if the insider knows the price in ten years, and after two weeks if the insider knows the price in four. After a quarter of the horizon it is $28.2$ percent, and after nine tenths $8.0$ percent.

*The exact theorem.* Let $B$ be a Brownian motion and $0\lt t\lt T$. By page 5 of the paper the log wealth of the insider at $t$ less that of the honest trader is

$$
H=\frac{1}{2}\left(\frac{B_T^2}{T}+\log\frac{T}{T-t}-\frac{(B_T-B_t)^2}{T-t}\right).
$$

Let $a$ and $b$ be independent standard normal variables and $f=\frac{t}{T}$. Then

$$
P(H\lt0)=P\left(a^2-b^2\gt\frac{-\log(1-f)}{\sqrt{f}}\right)\lt\frac{1}{2}.
$$

So for a fixed $f$ the chance is the same for all $T\gt0$. It falls strictly as $f$ grows. For a fixed $T$ an earlier $t$ is always better for the honest trader, and for a fixed $t$ a longer $T$ is always better. So there is no best time and no best horizon in these two cases either.

*What it does not say.* The formula for $H$ is cited from the paper. It rests on the forward integral and on the two best portfolios with logarithmic utility. Other utilities, a limit on debt, or a ban on short selling would give another formula, and nothing is said about them. The result compares the two traders at a time $t$ before $T$. It is about who is ahead and not by how much: the insider's average gain in log wealth, which the paper gives, also depends only on $f$. We claim no error in the paper. It says itself that the maximum was seen for the lower bound only.

*Lean.* The theorem to read is `HonestInsider.answer` in [Main.lean](Main.lean). Its first part is the answer to the printed question, and the others are the further statements above. The Brownian motion is the one of Mathlib. `ex_answer` gives the same formula for a concrete example, built from two independent normal variables at two times only, which is not a whole Brownian motion. The formula for $H$ is a definition there, taken from page 5 of the paper, and its derivation is not in Lean. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/elizalde-escudero-optimal-horizon/Main.lean`.

*Known before.* The model, the formula for $H$, the lower bound and the fact that the chance is positive are from the paper. That the insider's average gain in log wealth is $\frac{1}{2}\log\frac{T}{T-t}$ was known before it. The question was still open a year later: the doctoral thesis of Elizalde (Universidad Autónoma de Madrid, 2023, [10486/708131](https://hdl.handle.net/10486/708131)) repeats it in the same words.

*How we searched.* On 26 December 2026 we went through the five works that Semantic Scholar lists as citing the paper. We opened four of them, and none treats the question. The fifth, by Escudero (Physica Scripta, 2023), is on another subject by its title and was not opened. A second search was made by an AI session that had no part in the solution. It searched the full text of Elizalde's thesis and of a later thesis on insider trading by Ranilla Cortina (Universidad Complutense de Madrid, 2024), and it covered arXiv, DataCite and Zenodo. We found no earlier answer. The journal's own PDF could not be opened, so the words are those of the arXiv version. OpenAlex was not read.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
