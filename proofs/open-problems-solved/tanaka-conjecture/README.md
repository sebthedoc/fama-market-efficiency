# The least information that it takes to follow a moving value

Can a cleverer way of watching a moving value do with less information?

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

*Lean.* The theorem to read is `TSU.conjecture1` in [TSU/Main.lean](TSU/Main.lean). What it claims stands in one file of definitions, [TSU/Statement.lean](TSU/Statement.lean), and it has no assumption besides the setting above. That one linear sensor reaches both bounds is `TSU.min_attained` in [TSU/Min.lean](TSU/Min.lean). Lean 4.36.0 accepts all 39 files, built from nothing on 26 December 2026, and nanoda, a separate program that checks proofs written for Lean, accepts both theorems. They have no gap (no `sorry`) and no axiom of their own: Lean names only propext, Classical.choice and Quot.sound. The files use Mathlib, the public library of mathematics for Lean, which was taken ready-made and not built again. To run them: `lake exe cache get` in the folder `proofs/lean`, then, in the folder of these files, `bash rebuild.sh ../../lean/.lake/packages`. Or, in the folder of these files alone: `lake exe cache get`, then `lake build`. That way needs about 7.4 GB of disk besides the cache of the download, and more than 9 minutes the first time. Lean also checks that both rates are equal to the formula above (`TSU.R_eq_value`), so Theorem 2 of the paper is not taken on trust. Not in Lean: that a probability space with two independent Wiener processes exists, which is well known, and the figures of the example.

*Known before.* Gorbunov and Pinsker (*Problems of Information Transmission* 10(2), 1974) proved in Theorem 1 that on a finite span of time normal schemes are enough, in any number of dimensions. They also gave the rate for a single value (Examples 4 and 5). We did not find in their paper the formula above for several values, nor in their four later papers on the subject (1987 to 1991), which treat single values. The formula, for linear sensors only, is in the paper of 2017 and in a working paper of Miao (2019). In discrete time, for values seen step by step, the statement was proved by Tanaka, Kim, Parrilo and Mitter (*IEEE Transactions on Automatic Control* 62(4), 2017; [arXiv 1411.7632](https://arxiv.org/abs/1411.7632)). The conjecture can also be derived from their theorem by watching at shorter and shorter steps. Cuvelier, Ogden and Tanaka ([arXiv 2309.06504](https://arxiv.org/abs/2309.06504)) bound the rate for values seen at fixed steps when $A$ is stable (Lemma 5). Nakahira, Xiao, Kostina and Doyle ([arXiv 2510.21612](https://arxiv.org/abs/2510.21612)) treat a single value over all policies, and write in their introduction that the function for both discrete and continuous time was derived by Gorbunov and Pinsker. Our proof uses none of these theorems. Its tool, a normal guess of the values from the estimate put into the inequality of Gibbs, is standard.

*How we searched.* Two searches were made on 26 December 2026, one in later work and one in older work in English, Russian and other languages. They went through the works that cite the paper (ten in Semantic Scholar), the works that cite the discrete-time theorem, by title, and web searches by title, authors and topic. We found no earlier solution. Some places where one could stand were closed to us: the journal versions of two later papers by the same circle (arXiv 2202.02880 and 2309.06504, both read in part as preprints), the theses of T. Cuvelier and V. Zinage, and several older papers on filtering, among them Zakai and Ziv (1972), Galdos (1979, 1981) and Bucy (1982). OpenAlex gave no lists of citing works on that day, and Google Scholar was not used.

*The proof.* The Lean files contain all of it. The main half, that no record does better, is also written out for people in [PROOF.md](PROOF.md). There the other half is taken from the paper. An AI session that had no part in the solution read that proof step by step, and another held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
