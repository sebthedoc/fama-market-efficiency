# Proof

Put c_i = 2 P(type of i is 1) - 1, a_i = 2 q_i - 1 and v_i = 2(q_i - e_i) - 1, so a_i, v_i >= 0. With independent types the utility of i with guru g is 1/2 + c_i c_g a_g / 2; of a voter 1/2 + v_i / 2; on a cycle 1/2.

Two camps. If c_i > 0, a guru with c_g <= 0 gives at most 1/2, never more than voting. The same with signs turned. If c_i = 0, every guru gives 1/2 and voting is at least as good. So the camps c > 0 and c < 0 can be settled apart, and the rest vote.

One camp. Within a camp write w_g = |c_g| a_g and theta_i = v_i / |c_i|. Agent i prefers guru g to voting if w_g > theta_i, and prefers gurus with larger w: all agree on the order of the gurus and differ only in the threshold.

Lemma. For every finite set S, every network and all numbers theta, w there is a profile without cycles from which nobody gains by voting or by turning to a neighbour whose delegations do not lead back to him.

Proof by induction on the size of S. Let A have the largest w. Let T be the set of those who reach A through agents with theta < w_A (A itself included).

(1) T = S. Let A vote and the others delegate to A along a tree. They have the best guru there is; A can turn only to those who lead back to A.

(2) T smaller than S. By induction the agents outside T have such a profile among themselves. An agent outside T with a neighbour in T has theta >= w_A, so nothing in T can attract that agent, whatever T does. Now each i in T has a best offer from outside, o_i. If o_i > theta_i, replace both theta_i and w_i by o_i: such an agent, instead of voting, would take the offer and hand it on. By induction T with the new numbers has such a profile. Put the two together, letting those of T who vote and have o_i > theta_i take their offer. For i in T the options inside T are settled by the second profile, the offers from outside are at most the new theta_i. For i outside T, every guru has w at most w_A. So nobody gains. QED

Back in the game. If i turns to j and the path from j comes back to i, there is a cycle and i gets 1/2, not more than before. Otherwise i gets the guru of j, which the lemma covers.

Only existence is proved; how fast such a profile can be found is not treated.
