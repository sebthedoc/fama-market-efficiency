# Proof: one vector of thresholds per bank is enough under min-clearing

**Setting (Hoefer and Wilhelmi, Section 2).** Bank v has external assets b_v >= 0. A debt e has size c_e > 0. A flow f gives v the assets b_v plus what flows in. Each bank pays by monotone functions of its assets and spends all until its debts are paid. The min-clearing state is the least feasible flow. A strategy with one vector of thresholds t pays first the amounts t_e in some suitable way A, then the rest c_e - t_e in some suitable way B.

Call a bank reachable if a path of debts leads to it from a bank with b > 0. Under min-clearing only reachable banks ever pay.

**Step 1. The thresholds.** There are t with 0 <= t_e <= c_e and a ranking of the banks such that
- (a) every reachable bank has a strict surplus: the t it pays out sum to less than b_v plus the t it takes in;
- (b) every debt of a reachable bank with t_e < c_e goes up in the ranking.

*Proof.* Take a flow that respects assets (out <= b + in) and has the largest total. It has no cycle of unsaturated debts among reachable banks, since money could be added round such a cycle. So it can be ranked as in (b). Among all pairs of a flow and a ranking with (b) and out <= b + in, take one where the set C of reachable banks with out = b + in is smallest. Suppose C is not empty.
- If a debt from a reachable bank outside C into C is unsaturated, raise it a little. The payer has a surplus, the receiver leaves C, and (b) still holds. C got smaller, a contradiction.
- So all such debts are saturated. Now put C first in the ranking, before all other banks, and keep the order inside each part. (b) still holds. Some debt from C to a bank outside C carries money: otherwise b = 0 on C and nothing flows in from outside, but C is reachable and every debt into it from a reachable bank outside is saturated. Lower this debt a little. It goes up in the new ranking, so (b) holds. The payer leaves C and the receiver keeps a surplus. C got smaller, a contradiction.

**Step 2. The first class is always paid in full, in whatever way A pays.** Let f be a feasible flow and call v poor if its assets are below T_v, the sum of its thresholds. Let d_e = max(0, t_e - f_e). A bank that is not poor has d = 0 on all its debts. A poor bank pays out all its assets, so the d it pays out sums to T_v minus its assets, and by (a) this is strictly less than the d it takes in. Summing over all banks, the total of d would be less than itself if some bank were poor. So nobody is poor, and f_e >= t_e for all e.

**Step 3. Strong equilibrium.** By steps 1 and 2 every unsaturated debt of a reachable bank goes up in the ranking. Suppose a coalition deviates and every member gains. Among all banks that now have more, take the lowest in the ranking. Some debt into it now carries more, so it was unsaturated, and its payer is reachable. The payer is lower in the ranking, so it does not have more. Hence it is not in the coalition, plays as before and pays no more, because it pays by monotone functions. Contradiction.

Nothing was asked of A and B beyond being suitable. In particular reduction consistency is not used.
