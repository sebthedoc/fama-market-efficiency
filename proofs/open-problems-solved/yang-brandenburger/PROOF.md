# Agreement and common knowledge without certainty reflection

Questions: Yang and Brandenburger, Conditional Probability Spaces and the Structure of Agreement, arXiv 2605.30017, version 2, Section 5.3, page 11. The first theorem is proved in the Lean file in the folder `yang-brandenburger-agreement-no-reflection`, and the second in the one in `yang-brandenburger-common-certainty-knowledge`.

## First theorem: agreement

### Setting
The space is finite. Each person $i$, $A$ or $B$, has a family $G_i$ of nonempty events that covers the space and is closed under unions and nonempty intersections, and for each $G$ in it a probability $p_G$ with $p_G(G)=1$ and the chain rule $p_G(E)=p_G(F)p_F(E)$ for $E\subseteq F\subseteq G$. Let $m_i(x)$ be the smallest event of $G_i$ that contains $x$. A person is certain of $F$ in $x$ if $F$ has the probability one under $m_i(x)$. The families are 1-closed: if $F\subseteq G$ and $p_G(F)=1$, then $F$ is in the family.

Let $A^0$ be the states in which $A$ gives $E$ the chance $q_A$, and $B^0$ the same for $B$ and $q_B$. Let $A^{n+1}$ be the states of $A^n$ in which $A$ is certain of $B^n$, and $B^{n+1}$ the states of $B^n$ in which $B$ is certain of $A^n$. The opinions are common certainty in $\omega$ if $\omega$ lies in all $A^n$ and $B^n$. Let $H$ be the smallest event that contains $\omega$ and is in both families. Local consistency says that $p_H$ is the same for both.

### Theorem
If the opinions are common certainty in $\omega$ and local consistency holds there, then $q_A=q_B$.

### Proof
*1. The limit.* The sets $A^n$ and $B^n$ shrink in a finite space, so from some $n$ on they are fixed sets $A'$ and $B'$. In each state of $A'$ person $A$ is certain of $B'$, and in each state of $B'$ person $B$ is certain of $A'$. The state $\omega$ lies in both.

*2. The support.* Let $S$ be the states of $H$ with a positive chance under $p_H$. Then $p_H(S)=1$, so $S$ is in both families. For an event $G\subseteq S$ of either family the chain rule gives $p_G(z)=\frac{p_H(z)}{p_H(G)}\gt0$ for all $z$ in $G$. So under such a $G$, to be certain of an event means that $G$ lies inside it.

*3. The common part.* Let $U$ be the states of $A'$ in $S$, and $V$ the states of $B'$ in $S$. If $x$ is in $U$, then $m_A(x)\subseteq S$, and $A$ is certain of $B'$. By 2, $m_A(x)\subseteq V$. In the same way $m_B(y)\subseteq U$ for $y$ in $V$. As $x$ is in $m_A(x)$, we have $U=V$. With each state $U$ contains the smallest events of both persons.

*4. $U$ is not empty.* If $\omega$ is in $S$, it is in $U$. Suppose that it is not. If $m_A(\omega)$ meets $S$ in $T$, then $T$ is in the family of $A$, and $p_H(T)=p_H(m_A(\omega))\gt0$. By the chain rule $A$ is certain of $T$ in $\omega$. $A$ is also certain of $B'$, so $T$ and $B'$ have a common state, and it lies in $V=U$. The same holds for $B$. If neither meets $S$, look at $S$ together with $\omega$. This event has the probability one, so it is in both families, and it is $H$. Then $m_A(\omega)$ and $m_B(\omega)$ contain only $\omega$. So the event that contains only $\omega$ is in both families and is $H$. This contradicts that $S$ is a nonempty part of $H$ without $\omega$.

*5. The average.* This is the argument of the paper. For $F\subseteq U$ put $L(F)=p_H(E\cap F)-q_Ap_H(F)$. By 2 and $U\subseteq A^0$ we have $L(m_A(x))=0$ for $x$ in $U$. Also $L(F\cup F')=L(F)+L(F')-L(F\cap F')$. We show $L(G)=0$ for each event $G\subseteq U$ of the family of $A$, by induction on the number of smallest events inside $G$. If there is only one, $G$ is that event. Else take a smallest event $M$ of some state that lies in no other one, and let $G'$ be the union of the others. Then $G=G'\cup M$. Both $G'$ and $G'\cap M$ have fewer smallest events inside, or $G'\cap M$ is empty. So $L(G)=0+0-0=0$.

By 3, $U$ is a union of smallest events of $A$, so it is in the family and $p_H(E\cap U)=q_Ap_H(U)$. In the same way $p_H(E\cap U)=q_Bp_H(U)$. As $U$ is a nonempty part of $S$, $p_H(U)\gt0$. So $q_A=q_B$. $\blacksquare$

### Where the paper used certainty reflection
It was used to show that the set of all states with common certainty contains the smallest events of its states. Without the condition this is shown here only inside the support $S$, and that is enough.

## Second theorem: a true event that is common certainty is common knowledge

### Setting
The space is finite. Each person $i$, $A$ or $B$, has a family of nonempty events that covers the space and is closed under unions and nonempty intersections, and for each $G$ in it a probability $p_G$ with $p_G(G)=1$. The families are 1-closed: if $F\subseteq G$ and $p_G(F)=1$, then $F$ is in the family. Let $m_i(x)$ be the smallest event of the family that contains $x$. In the state $x$ person $i$ is certain of $F$ if $F$ has the probability one under $m_i(x)$, and knows $F$ if $m_i(x)\subseteq F$.

Let $A^0$ and $B^0$ be the states in which $A$ and $B$ are certain of $E$. Let $A^{n+1}$ be the states of $A^n$ in which $A$ is certain of $B^n$, and $B^{n+1}$ the states of $B^n$ in which $B$ is certain of $A^n$. $E$ is common certainty in a state that lies in all of them. Common knowledge is defined in the same way, from the same first sets, with "knows" in place of "is certain of".

### Theorem
If $E$ is common certainty in $\omega$ and $\omega$ lies in $E$, then $E$ is common knowledge in $\omega$.

### Proof
*1. Certain of something true.* This is Lemma 1 of the paper. If $x$ is in $F$ and $i$ is certain of $F$ in $x$, then $m_i(x)\subseteq F$. For $m_i(x)\cap F$ has the probability one, so it is in the family. It contains $x$, and $m_i(x)$ is the smallest such event.

*2. Smaller evidence.* If $y$ is in $m_i(x)$, then $m_i(y)\subseteq m_i(x)$. So whoever knows $F$ in $x$ is certain of $F$ in each $y$ of $m_i(x)$.

*3. A set that is closed for both.* Let $J$ be the states of $E$ in which $E$ is common certainty. Let $x$ be in $J$ and $y$ in $m_A(x)$. We show that $y$ is in $J$. In $x$ person $A$ is certain of $E$ and of all $B^n$, and $x$ lies in all of them. By 1, $m_A(x)$ lies inside $E$ and inside all $B^n$. So $y$ does too. By 2, $A$ is certain of $E$ and of all $B^n$ in $y$ as well. So $y$ is in $A^0$, and step by step in all $A^n$. This says that $y$ is in $J$. The same holds for $B$.

*4. Knowledge.* All states of $J$ are in the first sets $A^0$ and $B^0$. If $J$ lies inside the sets of step $n$ for common knowledge, then in each $x$ of $J$ both know these sets, because $m_A(x)$ and $m_B(x)$ lie inside $J$ by 3. So $J$ lies inside the sets of step $n+1$. Hence $E$ is common knowledge in each state of $J$, and $\omega$ is one of them. $\blacksquare$

By 3, both also know $E$ in each state of $J$. So the theorem holds too if common knowledge starts from knowing $E$. The chain rule is not used.
