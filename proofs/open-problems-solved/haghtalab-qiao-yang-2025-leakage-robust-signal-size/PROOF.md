# A clique of leaks can cost the sender less than a star

The question is from Section 5 of Nika Haghtalab, Mingda Qiao and Kunhe Yang, Leakage-Robust Bayesian Persuasion, arXiv:2411.16624v2, page 20: "is $k$-clique always harder than $k$-star?" The Lean file is [Main.lean](Main.lean). This text gives the same proof in words.

## The model

The state is $0$ or $1$, each with the chance $\frac{1}{2}$. There are $n$ receivers. A scheme consists of two laws $\mu_0$ and $\mu_1$ on a finite set $S_1\times\cdots\times S_n$. In state $\omega$ the messages $(s_1,\ldots,s_n)$ are drawn from $\mu_\omega$, and receiver $i$ gets $s_i$. Some messages leak. What receiver $i$ sees is then $s_i$ and the leaked ones. Receiver $i$ acts when

$$
\mu_0(\text{what is seen})\le\theta_i\cdot\mu_1(\text{what is seen}).
$$

We take $\theta_1=1$ and $\theta_i=\varepsilon=\frac{1}{20}$ for $i\ge2$. The sender gains $1$ if receiver 1 acts, and $c\gt0$ more if all act.

In a *$k$-clique* $k$ receivers, drawn at random, see each other's messages. In a *$k$-star* one receiver, the centre, is drawn at random, then $k$ of the others, and the centre sees their messages. The draw is independent of the messages, and the sender does not know it. Nobody else sees more than the own message.

For $i\ge2$ let $E_i$ be the event that $\mu_0(s_i)\le\varepsilon\mu_1(s_i)$: receiver $i$ acts on the own message alone. Write $p_i=\mu_1(E_i)$, $p_{ij}=\mu_1(E_i\cap E_j)$ and $p_{234}=\mu_1(E_2\cap E_3\cap E_4)$. Adding up over the messages in $E_i$ gives

$$
\mu_0(E_i)\le\varepsilon p_i.\qquad(1)
$$

## One inequality for a centre who is receiver 1

Suppose that receiver 1 is the centre and sees $s_1$, $s_j$ and $s_l$. In state $0$ the probability that receiver 1 acts is at most

$$
\varepsilon(p_j+p_l)+1-(p_j+p_l-p_{jl}).\qquad(2)
$$

Whether $E_j$ or $E_l$ happens can be read off from what is seen. On $E_j\cup E_l$ the probability in state $0$ is at most $\varepsilon(p_j+p_l)$ by (1). Outside it receiver 1 acts only on what satisfies $\mu_0\le\mu_1$. So this part is at most $\mu_1$ of the outside, which is $1-(p_j+p_l-p_{jl})$.

## Four receivers: a 3-clique against a 2-star

Let $n=4$ and $c=\frac{1}{5}$.

*A scheme for the clique.* Receiver 1 always gets a plus. Receivers 2, 3 and 4 get signs. In state $1$ they are drawn evenly from the four triples with an even number of minuses, in state $0$ from the four with an odd number. Any two of the three signs have the same law in both states.

With the chance $\frac{1}{4}$ the clique is $\lbrace2,3,4\rbrace$. Its members see all signs and know the state. In state $1$ all four act, in state $0$ only receiver 1. The sender gains $1+\frac{c}{2}$ on average. With the chance $\frac{3}{4}$ receiver 1 is in the clique. Then everybody sees at most two of the signs, which has the same probability in both states. Receiver 1 acts and the others do not. The sender gains $1$. The average is

$$
\frac{1}{4}\left(1+\frac{c}{2}\right)+\frac{3}{4}=1+\frac{c}{8}=\frac{41}{40}.
$$

*Every scheme under the star.* Let $P_1=p_2+p_3+p_4$ and $P_2=p_{23}+p_{24}+p_{34}$. The centre is each receiver with the chance $\frac{1}{4}$. A receiver $i\ge2$ who is not the centre acts exactly on $E_i$.

In state $1$ receiver 1 acts with a probability of at most $1$. All act only if all receivers other than the centre do. For the centre 1 this has a probability of at most $p_{234}$, for the centre 2 at most $p_{34}$, and so on. So the gain in state $1$ is at most

$$
1+\frac{c}{4}\left(p_{234}+P_2\right).
$$

In state $0$ all act with a probability of at most $\mu_0(E_i)\le\varepsilon p_i$ for any $i\ge2$ that is not the centre. Take the average over these $i$. For the centre 1 it is $\frac{\varepsilon}{3}P_1$. The centres 2, 3 and 4 together give $\varepsilon P_1$. With the weight $\frac{1}{4}$ for each centre the bonus is at most $\frac{c\varepsilon}{3}P_1$. Receiver 1 acts with a probability of at most $1$ when the centre is 2, 3 or 4. When receiver 1 is the centre, the two others are one of three pairs, each star with the chance $\frac{1}{12}$, and (2) holds. Each $p_i$ is in two pairs. So the gain in state $0$ is at most

$$
\frac{3}{4}+\frac{1}{12}\left(3+P_2-2(1-\varepsilon)P_1\right)+\frac{c\varepsilon}{3}P_1.
$$

The average of the two states is at most

$$
1+\frac{3cp_{234}+(3c+1)P_2-(2-2\varepsilon-4c\varepsilon)P_1}{24}.
$$

Now $3p_{234}\le P_2$, and $P_2\le P_1$ because $p_{ij}\le\frac{p_i+p_j}{2}$. The numerator is therefore at most

$$
\left(4c-1+2\varepsilon+4c\varepsilon\right)P_1=\left(\frac{4}{5}-1+\frac{1}{10}+\frac{1}{25}\right)P_1=-\frac{3}{50}P_1\le0.
$$

No scheme brings more than $1$ under the $2$-star, and the clique allows $\frac{41}{40}$. $\blacksquare$

## Three receivers: a 2-clique against a 2-star

Let $n=3$ and $c=\frac{1}{4}$. Here $k=2$ in both, as in the printed question.

*A scheme for the clique.* Receiver 1 always gets a plus. In state $1$ receivers 2 and 3 get the same sign, in state $0$ opposite signs, and each of the two possibilities has the chance $\frac{1}{2}$. With the chance $\frac{1}{3}$ the clique is $\lbrace2,3\rbrace$. Its members then know the state, and the sender gains $1+\frac{c}{2}$. Otherwise only receiver 1 acts. The average is $1+\frac{c}{6}=\frac{25}{24}$.

*Every scheme under the star.* The centre sees everything. As before, the gain in state $1$ is at most

$$
1+\frac{c}{3}\left(p_{23}+p_2+p_3\right),
$$

and in state $0$ at most

$$
\frac{2}{3}+\frac{1}{3}\left(1+p_{23}-(1-\varepsilon)(p_2+p_3)\right)+\frac{c\varepsilon}{2}(p_2+p_3).
$$

The average is at most

$$
1+\frac{(c+1)p_{23}-\left(1-\varepsilon-c-\frac{3}{2}c\varepsilon\right)(p_2+p_3)}{6}
=1+\frac{\frac{5}{4}p_{23}-\frac{109}{160}(p_2+p_3)}{6}.
$$

Since $p_{23}\le\frac{p_2+p_3}{2}$, the numerator is at most $\left(\frac{5}{8}-\frac{109}{160}\right)(p_2+p_3)=-\frac{9}{160}(p_2+p_3)\le0$. No scheme brings more than $1$. $\blacksquare$

## Remarks (on paper only)

*Why two examples.* In a $k$-clique a receiver sees at most $k-1$ messages of others, in a $k$-star the centre sees $k$. With the same $k$ the star has the advantage of one more leaked message to a single person. For $k=1$ this decides everything: a $1$-clique has no leak at all. With four receivers the $3$-clique and the $2$-star are equal in this respect, and the clique still allows more.

*Who knows the pattern.* If the sender knew the star or the clique before writing the messages, a clique on the same receivers would be no better than the star. This follows from Babichenko, Talgam-Cohen, Xu and Zabarnyi, arXiv:2111.09789, Theorem 7. The examples work because the pattern is random and the sender does not know it.
