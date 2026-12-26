# The exact critical prefactor for consensus with growing epochs

Question of Lehrer and Shaiderman, The Logarithmic Threshold for Consensus Under Expanding Communication Epochs, arXiv 2612.23907, version 1, Section 6, item 1. The file `Whole.lean` proves the theorem.

## Setting
There are $n\ge3$ agents with opinions $x_i(t)$. At every step $x_i(t+1)=\sum_jw_{ij}(t)x_j(t)$ with weights that are not negative and sum to $1$ for each $i$. Agent $i$ *hears* $j\ne i$ at step $t$ if $w_{ij}(t)\gt0$. Let $0\lt\eta\le\frac{1}{2}$ and $\lambda=\log(1/\eta)$.

*Assumption 1 of the paper.* Every $w_{ii}(t)$ and every positive $w_{ij}(t)$ is at least $\eta$. Time is cut into epochs, and the links of each epoch together connect every agent to every other. So in every epoch each nonempty set of agents that is not everybody hears someone outside it. Let $\Delta_k$ be the length of epoch $k$.

*Consensus* means that from every start all opinions tend to one limit. Put $m=\lfloor(n-1)/2\rfloor$ and

$$c^{\ast}=\frac{1}{m\lambda}.$$

*Theorem.* If $c\lt c^{\ast}$ and $\Delta_k\le c\log k+\beta$ for all $k$, there is consensus. For every $\rho\gt c^{\ast}$ some network under Assumption 1 with $\rho\log k\le\Delta_k\le\rho\log k+\beta$ for a $\beta$ has none. For odd $n$ there is consensus at $c=c^{\ast}$ too.

Two facts are used throughout. The largest opinion never rises and the smallest never falls, so the range $D(t)$ never grows. And if opinions are measured by their distance $A_i\ge0$ below a number that is at least the largest one, then

$$A_i(t+1)\ge\eta A_j(t)\quad\text{for }j=i\text{ and for every }j\text{ that }i\text{ hears at step }t.\qquad(1)$$

It is enough to treat opinions that are numbers; for vectors take one coordinate at a time.

## Part 1. Consensus for odd $n$, also at $c^{\ast}$
This part is not new in substance: its counting step is Proposition 9 in the open draft of Cao, Morse and Anderson (2008).

Let $n=2m+1$. Take $m$ epochs in a row, with $T$ steps together from time $s$ to time $e$. For an agent $i$ let $S_i(t)$ be the set of all $j$ whose opinion at time $t$ enters $x_i(e)$ with a weight of at least $\eta^{e-t}$. Then $S_i(e)=\lbrace i\rbrace$. Going one step back, everybody in the set stays in it, and everybody whom a member hears at that step joins it, since each step costs at most a factor $\eta$. In a full epoch a set that is not everybody hears someone outside it. So $S_i$ gains at least one agent per epoch, and $S_i(s)$ has at least $m+1$ members.

For two agents $i,i'$ the sets $S_i(s)$ and $S_{i'}(s)$ have together at least $2m+2\gt n$ members. So they share some $j$, and both $x_i(e)$ and $x_{i'}(e)$ contain $x_j(s)$ with a weight of at least $\eta^T$. The rest of the weights is $1-\eta^T$ for both, so $x_i(e)-x_{i'}(e)\le(1-\eta^T)D(s)$, and

$$D(e)\le(1-\eta^T)D(s).$$

Now cut the epochs into blocks of $m$. In block $r=1,2,\dots$, which starts after epoch $mr$, $T\le mc\log(m(r+1))+m\beta$, so $\eta^T$ is at least a positive constant times $(r+1)^{-mc\lambda}$. If $c\le c^{\ast}$, then $mc\lambda\le1$, and the sum of these numbers over $r$ is infinite. So $D$ tends to zero from any starting time. The largest opinion falls and the smallest rises to one common limit.

## Part 2. Consensus for even $n$ and $c\lt c^{\ast}$
Let $n=2m+2$ with $m\ge1$.

*Proposition.* Let $0\lt\varepsilon\le1$, $L\ge\frac{6}{\varepsilon}$, $\theta=(m+\varepsilon)L$ and $N=m(\lceil2/\varepsilon\rceil+3)$. If $N$ epochs in a row all have length at most $L$, then the range at their end is at most $(1-\eta^\theta)$ times the range $D$ at their start.

*Proof.* Suppose not; then $D\gt0$. Let $M_0$ and $m_0$ be the largest and the smallest opinion at the start, and $A_i=M_0-x_i\ge0$, $B_i=x_i-m_0\ge0$, so $A_i+B_i=D$. The range is more than $(1-\eta^\theta)D$ at all times of the window. So at every time some $A_i$ and some $B_j$ are less than $D\eta^\theta$. Both $A$ and $B$ satisfy (1).

Call $i$ *near the top* at time $s$ if $A_i(s)\le D\eta^3$, and *near the bottom* if $B_i(s)\le D\eta^3$. Nobody is both, since $2\eta^3\lt1$. For $s\le t$ let

$$V_t(s)=\left\lbrace i:A_i(s)\le D\eta^{\theta-(t-s)}\right\rbrace.$$

- (a) $V_t(t)$ is not empty, and $V_t(s)\subseteq V_{t'}(s)$ if $t\le t'$.
- (b) If $i\in V_t(s+1)$, then $i$ and everybody whom $i$ hears at step $s$ are in $V_t(s)$, by (1). So $V_t$ can only grow going back. If it is the same at $s$ and $s+1$, its members hear nobody outside it at step $s$. Over a full epoch going back it gains at least one agent, unless it is everybody.
- (c) If $t-s\le\theta-3$, all of $V_t(s)$ is near the top at $s$. This covers $t-s\le mL$, since $\varepsilon L\ge3$.

The same holds with $B$ for the bottom.

*Step 1. Two equal sides.* Let $\tau_k$ be the start of epoch $k$, and let $m$ more epochs from there on lie in the window. The set $V_{\tau_{k+m}}(\tau_k)$ is near the top by (c), so it is not everybody. By (b) it has at least $m+1$ members. The same holds at the bottom. As $n=2m+2$, exactly $m+1$ agents are near the top at $\tau_k$, the set $H_k$, and the other $m+1$ are near the bottom, the set $K_k$. Since $V_{\tau_{k+m}}$ starts with at least one member at $\tau_{k+m}$, gains at least one per epoch and ends with $m+1$, it has exactly $j+1$ members at $\tau_{k+m-j}$ for $0\le j\le m$.

*Step 2. The first contact.* Let $y_k$ be the first step of epoch $k$ at which someone in $H_k$ hears someone in $K_k$ or the reverse, and $\varphi_k=y_k-\tau_k$, so $0\le\varphi_k\le L-1$. Until $y_k$ each side hears only itself, so $H_k$ is still near the top and $K_k$ near the bottom at time $y_k$. After this step, whoever is near the top at time $y_k+1$ is in $H_k$ and did not hear $K_k$ at step $y_k$. For if $i$ is in $K_k$ or hears $v$ in $K_k$, then (1) gives $A_i(y_k+1)\ge\eta D(1-\eta^3)\gt D\eta^3$. The same holds with the sides exchanged.

*Step 3. The first contact comes later and later.* Claim: if epochs $k,\dots,k+2m-1$ are in the window, then

$$\varphi_{k+m}\gt\varphi_k+\varepsilon L-3.$$

Suppose not. Let $z=y_{k+m}+1$. By symmetry let someone in $H_{k+m}$ hear $K_{k+m}$ at step $y_{k+m}$. For $1\le j\le m$ write $V^j$ for $V_t$ with $t=\tau_{k+m+j}$. By step 1, $V^j$ has $j+1$ members at the start of epoch $k+m$ and $j$ at its end. So at $z$ it has $j$ or $j+1$. If $j$, it is constant from $z$ to the end of the epoch; if $j+1$, it is constant from the start of the epoch to $z$.

(i) *$V^m(z)$ has $m$ members.* By (c) it is near the top at $z$. By step 2 it lies in $H_{k+m}$ and lacks at least one member of it.

(ii) *$V^1(z)$ has two members.* Suppose it is $\lbrace a\rbrace$. Then $V^1=\lbrace a\rbrace$ from $z$ to $t=\tau_{k+m+1}$, so by (b) $a$ hears nobody in this time, and the opinion of $a$ does not move. So $A_a(z)=A_a(t)\le D\eta^\theta$, that is $a\in V_z(z)$. But $a$ hears someone in epoch $k+m$, so this is before $z$, and $V_z$ has at least two members at $\tau_{k+m}$. Going back through epochs $k+m-1,\dots,k+1$ it has at least $m+1$ at $\tau_{k+1}$. Let $s'=y_k+1$. Then

$$z-s'=\tau_{k+m}-\tau_k+\varphi_{k+m}-\varphi_k\le mL+\varepsilon L-3=\theta-3.$$

By (c) and step 2, $V_z(s')$ lies in $H_k$ and contains nobody who heard $K_k$ at step $y_k$. It has at least $m+1$ members, so it is $H_k$, and nobody in $H_k$ heard $K_k$ at step $y_k$. Then $V_z=H_k$ from $s'$ to $\tau_{k+1}$, and by (b) $H_k$ hears nobody outside in this time. Before $y_k$ it did not either. So $H_k$ hears nobody outside in the whole epoch $k$, which is not possible.

(iii) For $m=1$, (i) and (ii) contradict each other. For $m\ge2$, $V^j(z)$ has $j+1$ members at $j=1$ and $j$ at $j=m$. So for some $j$ with $1\le j\lt m$, $V^j(z)$ has $j+1$ members and $V^{j+1}(z)$ has $j+1$ members too. By (a) the first lies in the second, so both are the same set $Z$. Now $V^j=Z$ from the start of epoch $k+m$ to $z$, and $V^{j+1}=Z$ from $z$ to its end. By (b) $Z$ hears nobody outside in the whole epoch, which is not possible. This proves the claim.

*Step 4. The end.* Since $\varepsilon L\ge6$, $\varepsilon L-3\ge\frac{\varepsilon L}{2}$. Start at the first epoch $k$ of the window and use the claim $i=\lceil2/\varepsilon\rceil$ times. Then $\varphi_{k+im}\ge\frac{i\varepsilon L}{2}\ge L$, but $\varphi\le L-1$. The epochs used number at most $m(i+1)\lt N$. This contradiction proves the proposition.

*Consensus.* Let $c\lt c^{\ast}$; we may take $c\ge0$ and $\beta\ge0$. Choose $\varepsilon$ in $(0,1]$ with $(m+\varepsilon)c\lambda\le1$. Cut the epochs into windows of $N$, and in window $r$ use $L_r=\max(c\log(Nr)+\beta,\frac{6}{\varepsilon})$. The range shrinks at least by the factor $1-\eta^{(m+\varepsilon)L_r}$, and for large $r$ the power is a positive constant times $r^{-(m+\varepsilon)c\lambda}$. The sum over $r$ is infinite, so the range tends to zero.

## Part 3. A network without consensus for every $\rho\gt c^{\ast}$
*The network.* Number the agents $0,\dots,n-1$ in a line. Agent $m$ is the *relay*. On its left are $m$ agents with the *anchor* $0$, on its right $n-1-m\ge m$ agents with the anchor $n-1$. For $k=0,1,\dots$ let

$$\ell_k=\lceil\rho\log(k+K)\rceil,\qquad L=\ell_k+n,$$

with a whole number $K\ge\max(\rho,2)$ so large that $\sum_k\eta^{m\ell_k}\le\frac{1}{4}$. This is possible because $\eta^{m\ell_k}\le(k+K)^{-m\rho\lambda}$ and $m\rho\lambda\gt1$. Also $\ell_{k+1}\le\ell_k+1$, since $\rho\log\frac{k+1+K}{k+K}\le\frac{\rho}{K}\le1$.

Epoch $k$ (counted from $0$) has $L+2$ steps. For even $k$ the left is the *near* side and the right the *far* side, for odd $k$ the reverse. In every step each agent hears at most one other, with the weight $w$, and keeps the weight $1-w$ on the own opinion.

- *First step, $w=\eta$.* The neighbour of the relay on the near side hears the relay. The relay hears the near anchor. Every other agent hears the anchor of its side.
- *The $L$ middle steps, $w=1-\eta$.* The relay hears the far anchor. Every other agent hears the anchor of its side.
- *Last step, $w=\eta$.* Every agent hears its neighbour in the direction of the relay, except that the relay and its neighbour on the near side stand still.

An anchor that would hear itself stands still. All weights in use are $\eta$, $1-\eta$ or $1$, so at least $\eta$. In each epoch every agent is heard by its neighbour on the side away from the relay, and the relay hears both anchors. So the links of the epoch connect everybody to everybody. Counted from $1$, epoch $k$ has a length between $\rho\log k$ and $\rho\log k+\rho\log K+n+3$. Assumption 1 and the bounds on the length hold.

*The start.* The agents $0,\dots,m$ have the opinion $1$ and the others $0$.

*What one side loses.* Look at one side with $D$ agents, $D\ge m$. Let $y_d$ be the opinion of the agent at distance $d$ from the relay if it is the left side, and one minus the opinion if it is the right. Let $y_0$ be the same for the relay. The anchor has the distance $D$. Claim: at the start of epoch $k$, with $\ell=\ell_k$ and $C=1-\sum_{i\lt k}\eta^{D\ell_i}$,

$$y_D\ge C,\qquad y_d\ge C-\eta^{d\ell}\ (1\le d\lt D),\qquad y_0\ge C-\eta^\ell\ \text{if the side is near.}\qquad(2)$$

At $k=0$ all these numbers are $1$ and it holds. Suppose it holds at the start of epoch $k$, and put $C_1=C-\eta\,\eta^{D\ell}$.

*After the first step.* The anchor moves only if $D=1$ and the side is near. Then $y_D\ge(1-\eta)C+\eta(C-\eta^\ell)=C_1$. The neighbour of the relay on the near side mixes two numbers that are at least $C-\eta^\ell$. All others move towards the anchor. So $y_D\ge C_1$ and $y_d\ge C_1-\eta^{d\ell}$ for $1\le d\lt D$.

*After the middle steps.* The anchor stands still, and the distance to it shrinks by the factor $\eta$ in every step. So $y_d\ge C_1-\eta^{L+d\ell}$ for $1\le d\lt D$. On the far side the relay goes to the anchor, and $y_0\ge C_1-\eta^L$.

*After the last step.* An agent at distance $d\lt D$ that hears its neighbour mixes $y_d$ and $y_{d-1}$, so $y_d\ge C_1-\eta^{L+(d-1)\ell}$. Here

$$L+(d-1)\ell=d\ell+n\ge d(\ell+1)\ge d\,\ell_{k+1}.$$

The neighbour of the relay on the near side stands still and has the better bound $C_1-\eta^{L+\ell}$. The anchor loses at most $\eta\,\eta^{L+(D-1)\ell}\le\eta\,\eta^{D\ell}$ more. So

$$y_D\ge C-2\eta\,\eta^{D\ell}\ge C-\eta^{D\ell}.$$

This is the $C$ of the next epoch, call it $C'$, and $C'\le C_1$. So $y_d\ge C'-\eta^{d\ell_{k+1}}$. The far side is the near one in the next epoch, and there $y_0\ge C_1-\eta^L\ge C'-\eta^{\ell_{k+1}}$. So (2) holds at the start of epoch $k+1$.

*No common limit.* Since $D\ge m$, $C\ge1-\sum_i\eta^{m\ell_i}\ge\frac{3}{4}$ always. So at the start of every epoch agent $0$ has an opinion of at least $\frac{3}{4}$ and agent $n-1$ one of at most $\frac{1}{4}$. $\blacksquare$

## Remark
For even $n$ and $c=c^{\ast}$ neither part applies, and we do not know what happens.

## Example
Let $n=5$ and $\eta=\frac{1}{2}$, so $m=2$ and $c^{\ast}=\frac{1}{2\log2}=0.7213$. Take $\rho=1$ and $K=600$. Then $\sum_k(k+K)^{-2\log2}\lt\frac{1}{4}$. The first epoch has $7+5+2=14$ steps. By the proof agent $0$ stays at $\frac{3}{4}$ or more and agent $4$ at $\frac{1}{4}$ or less for ever.
