# Proof in words

Write n = nB + nS; both sides are of order N. The proof follows `Main.lean`; names of lemmas are in brackets.

**The mechanism** (`mech`). Put agent number i of each side into group i mod K. The price p_k of group k is the clearing price of the whole market when the reports of group k are replaced by 0. An agent wants a unit if its value reaches p_k (a cost: if it does not exceed p_k), where the value is read with the own report and the reports of the other groups; the other members of the own group count as type 0 for a buyer and as type 1 for a seller. In each group as many units are traded as the shorter side wants, first come first served by number. For each traded unit an agent pays, or a seller receives, the lowest value (highest cost) at which the unit would still have been wanted.

**Properties** (`mech_ic`, `mech_ir`, `mech_clears`, `mech_no_deficit`). Neither the price of the own group nor what the others leave depends on the own report, and by monotonicity and single crossing the own report only decides which units are wanted at a fixed payment. A buyer pays at least p_k for every unit, a seller receives at most p_k, and within a group equally many units are bought and sold.

**Deviations** (`Rdev`, `dev_interval`, `Rdev_mean`). For a set A of agents of one side, cut [0,1] into 2^L dyadic intervals. The number of types in any interval differs from its mean by at most a random quantity R(A) that does not depend on the interval, with mean at most 2(L+1)√|A| + 2M|A|/2^L. One level of the chain costs at most the square root of a sum of squares, which has mean at most √|A|.

**Few units lie near any price** (`window`). By the lower half of Assumption 2, units with values in an interval of length h come from types in an interval of length h/β. So at most m(nMh/β + R) units have values there.

**The prices of the groups** (`change_group`, `wants_ref`, `mid`). Replacing the reports of a group moves every value by at most δ = 2αρ + 1/K, where ρ = 2/K bounds the share of a group in its side. Hence only the units between p_k and the clearing price c, with a margin 2δ, can be judged differently by the group's price and by c. The number of units of the whole market that lie there is at most m times the size of the group, plus the units in short intervals near c and near p_k.

**One group** (`share`, `left_over`, `loss_le`). The group is a sample of the market. The units of the group between p_k and c are its share ρ of those in the market, up to deviations; that is of order ρ · (n/K). The same bound holds for the difference between demand and supply in the group, because at c demand and supply of the whole market nearly agree (`balance`). A competitive allocation agrees with "wanted at c" except near c (`ref_comp`).

**Sum** (`bound`, `bound_mean`). Over the K groups the loss is at most

m n (8/K + 12 · 8Mδ/β + K(1/nB + 1/nS)) + 18 m R + 3m Σ_k R_k,

where R is the deviation of the whole market, with mean of order √N log N, and Σ_k R_k has mean of order K · √(N/K) log N = √(KN) log N. Per agent this is of order 1/K + √(K/N) log N.

**The choice of K** (`arith`, `better_rate`). K = ⌈N^{1/3}⌉ makes both terms at most N^{-1/3} log N up to a constant.

**Where the gain over N^{-1/6} comes from.** The loss inside a group is compared with the deviation of its sample over all intervals at once, of order √(N/K) up to the logarithm; the term K^5/N of the paper is replaced by √(K/N) log N.
