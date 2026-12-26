# Hiding orders from those who follow them

Can one market have both an equilibrium in which an informed investor hides orders and one without hiding?

*Who asked.* Liyan Yang and Haoxiang Zhu, Back-Running: Seeking and Hiding Fundamental Information in Order Flows, [Review of Financial Studies 33(4)](https://doi.org/10.1093/rfs/hhz070), 2020, pages 1484 to 1533. On pages 1506 and 1507:

"It would be desirable to further tighten the parameter range for which only one case of equilibrium is obtained, but we have not been able to do so. Likewise, we have been unable to analytically prove that a pure strategy equilibrium and a mixed strategy equilibrium do not coexist for a given set of parameters, although numerically we have always obtained a unique equilibrium."

An investor knows what a security is worth and trades in two rounds. Between the rounds others, the back-runners, see the first order more or less exactly and then trade on it. The investor may add noise to the first order, buying or selling a little at random, to hide what the order says. In a mixed equilibrium the investor does this, in a pure one not. The passage stands in the section on one informed investor.

*The answer.* The two kinds never exist for the same market. A mixed equilibrium exists exactly when the inequality (58) of the paper holds, a pure one exactly when the opposite strict inequality holds, and each is the only one of its kind. So except where the two sides are equal there is exactly one linear equilibrium. This settles the first sentence of the passage too.

*What it means for prices and markets.* Orders of large investors are watched, and some traders live from what they see. How much of the investor's knowledge reaches the price then depends on whether the investor hides. If both states were possible in one market, the price could tell much or little for no reason that one could name, and no data on that market would say which. The theorem excludes this. It is decided by three things: how many follow, how exactly they see, and how much other trade there is in the second round compared with the first. If one of these moves across the border, the investor changes from open to hidden trading. A supervisor who asks what better order data will do can therefore get one answer from the model and not two.

*An example with invented figures.* One back-runner sees the first order exactly. Trade by others has a spread (standard deviation) of $1000$ shares in the first round. The border then lies at a spread of about $943$ shares in the second round. With $700$ shares the investor hides nothing: the first order has a spread of about $725$ shares, all of it from information. With $2000$ shares there is more to lose in the second round, and the investor hides. The first order has a spread of about $577$ shares. The part that comes from information has a spread of $316$, the added noise one of $483$. In each case the theorem says that there is no other linear equilibrium.

*The exact theorem.* The value of the security is normal. There is one informed investor, there are $J\ge 1$ back-runners, and each sees the first order with a normal error of variance $\sigma_\varepsilon^2\ge 0$. Noise traders trade amounts with the variances $\sigma_u^2\gt 0$ in the first and $\sigma_U^2\gt 0$ in the second round. Put $\theta=\sigma_\varepsilon^2/\sigma_u^2$ and $\eta=\sigma_U^2/\sigma_u^2$, and

$$
G=(J-4\theta)\left(\frac{4\theta}{J}+\eta\left(\frac{J+2+4\theta}{J+1}\right)^2\right)-2(1+4\theta)
$$

Condition (58) of the paper is $G\gt 0$. For the symmetric linear equilibria of the paper, given by its equations (15) to (27):

- a mixed and a pure equilibrium never exist for the same parameters;
- a mixed one exists if and only if $G\gt 0$, a pure one if and only if $G\lt 0$;
- if $G\ne 0$, there is exactly one equilibrium.

*What it does not say.* It is about one informed investor. The model of the paper allows several, and for them nothing is shown. Equilibria that are not linear, or with added noise that is not normal, are outside, as in the paper. If $G=0$, neither kind exists by the strict definitions of the paper.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `no_coexistence`, `mixed_iff`, `pure_iff` and `exactly_one`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/yang-zhu-coexistence/Main.lean`. The file starts from the equations and second-order conditions by which the paper defines the two kinds on page 1495. That these describe the best choices of the traders is the work of the paper and is not in the file.

*Known before.* The model, the equations and the question are the work of Yang and Zhu. That a mixed equilibrium exists if and only if (58) holds, and is then the only mixed one, is their Proposition 3. For very large or very small values of the parameters they show which kind is the only one (Proposition 5). New here is the pure case for all parameters. Adding noise to hide information goes back to Huddart, Hughes and Levine (2001), and the two-round market to Kyle (1985).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read the titles of 251 works that cite the paper and the nearest of them, the pages of the authors, and searched arXiv, Zenodo, Crossref and the web. We found no earlier solution. Not opened: several older journal papers and the first versions on SSRN. The list of citing works in OpenAlex has not been read yet, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
