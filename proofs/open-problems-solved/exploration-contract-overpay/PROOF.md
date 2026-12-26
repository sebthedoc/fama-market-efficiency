# Proof on paper

Write u_ij = a_ij + t_ij, cap φ_i with sum_j p_ij max(u_ij - φ_i, 0) = c_i, and capped value κ_ij = min(u_ij, φ_i).

## 1. One box
Lemma. Let t >= 0 with cap φ. There is t' with 0 <= t' <= b and cap x <= φ such that every capped value falls or stays, κ'_j <= κ_j, and for every q >= 0 that does not fall in its argument
 sum_j p_j (b_j - t_j) q(κ_j) <= sum_j p_j (b_j - t'_j) q(κ'_j).

Proof. (a) Where u_j <= φ and t_j > b_j, lower t_j to b_j. The cap stays, and a negative term becomes 0. Call the new values v_j.
(b) Let F(y) = sum over v_j >= y of p_j max(a_j + b_j - y, 0): what a box could pay above y if the prizes that now stand at y or higher were paid in full. F falls in y. Let x be the largest y <= φ with F(y) >= c. It exists, and at x the inequality still holds.
(c) Prizes with v_j >= x and a_j + b_j >= x get a value between max(x, a_j) and a_j + b_j, moved by one common share so that the cap becomes exactly x. The share exists by continuity: at one end the sum is at most c, at the other it is F(x) >= c. The other prizes with v_j >= x get t'_j = b_j, and prizes with v_j < x keep v_j - a_j. So 0 <= t' <= b.
(d) Prizes below x contribute the same before and after. For those with v_j >= x, let w_j = p_j (a_j + b_j - v_j). For each level y in (x, φ] the weights above y sum to at most F(y) - c < 0, and above φ no capped value lies. Summing by layers, sum w_j q(κ_j) <= (sum w_j) q(x). And sum w_j <= F(x) - c, which is exactly what the new contract gives, since after the change every one of these prizes either has capped value x or gives the principal 0.

## 2. The agent's search
For any numbers of boxes the agent's best payoff is the expectation of max(0, max_i κ_i). There is a best policy that ends with the box of highest κ, ties going to the larger number of the box: open the closed box with the highest key (cap, number) as long as no open box has a higher key (value, number) and the key is not negative. Under it the principal gets
 W(t) = sum_i sum_j p_ij (b_ij - t_ij) q_i(κ_ij),
where q_i(x) is the chance that box i wins with height x. q_i rises in x and falls in the κ of the other boxes.
Apply the lemma to all boxes at once. The other boxes' κ fall, which raises q_i, and now b - t' >= 0. So W(t') >= W(t).

## 3. Ties
The policy of step 2 is a best one for the agent but perhaps not the one the principal likes best. Give the agent a small share e of what the principal gets: t_e = t + e (b - t), still >= 0. Then the agent's payoff of any policy becomes his old payoff plus e times the principal's. So every policy that is best at t_e gives the principal, at t, at least as much as any policy that is best at t; at t_e she keeps the share 1 - e of it. With step 2 at t_e: for every t >= 0 and every best policy π there is a bounded t' and a best policy at t' with at least (1 - e) times the principal's payoff from (t, π).

## 4. The maximum
There are finitely many policies. For each, the bounded contracts at which it is best for the agent form a closed and bounded set, and the principal's payoff is continuous there. So the maximum over bounded contracts and best policies is reached. By step 3 no contract t >= 0 gives more than 1/(1 - e) times it, for every e. This is the claim.
