# Fire sales asset by asset: a game without an equilibrium

Question: Bertschinger, Hoefer, Krogmann, Lenzner, Schuldenzucker and Wilhelmi, Equilibria and Convergence in Fire Sale Games, arXiv 2206.14429v3, Section 7, page 19. The model is that of Section 6 with $\alpha=1$. The file `Main.lean` proves the theorem. There the agents and assets are numbered 0 and 1, here 1 and 2.

## The game
The limit is $\lambda=9/5$ and the prices are $p_1(X)=4X$ and $p_2(X)=400X$. Agent 1 has other assets $404$, debts $360$, half of asset 1 and all of asset 2. Agent 2 has other assets $1$, debts $83/60$, half of asset 1 and nothing of asset 2.

Agent 1 keeps the part $u$ of its asset 1 and $v$ of its asset 2. Agent 2 keeps the part $w$ of its asset 1. What agent 2 chooses for asset 2 changes nothing, because it holds none. The amounts not sold are $(u+w)/2$ and $v$, so the prices are $2(u+w)$ and $400v$.

An agent who keeps something must have positive own money $e$ and risky assets $a\le\frac95 e$. Selling all is always allowed.

## Step 1: the only best answer of agent 1
For agent 1

$$a=404+u^2+uw+400v^2,\qquad e=44+u+w+400v.$$

Put $c=\frac{9}{10}-\frac{w}{2}$ and $R=\frac{w^2}{4}+\frac{9}{10}w+\frac{1}{100}$. Completing the squares gives

$$\tfrac95 e-a=R-(u-c)^2-400\left(v-\tfrac{9}{10}\right)^2.$$

So the limit says that $Q(u,v)=(u-c)^2+400(v-\frac{9}{10})^2$ is at most $R$. Let

$$t=\sqrt{R/401},\qquad u^{\ast}=c+t,\qquad v^{\ast}=\tfrac{9}{10}+t.$$

For $0\le w\le1$ we have $\frac{1}{100}\le R\le\frac{29}{25}$, hence $0\lt t\lt\frac{1}{10}$. So $u^{\ast}$ and $v^{\ast}$ lie between $0$ and $1$, and $Q(u^{\ast},v^{\ast})=401t^2=R$. The own money there is at least $404$, while selling all gives $44+w\le45$.

Let $(u,v)$ be allowed with own money at least as high, that is, $(u-u^{\ast})+400(v-v^{\ast})\ge0$. Then

$$(u-u^{\ast})^2+400(v-v^{\ast})^2=Q(u,v)-R-2t\left((u-u^{\ast})+400(v-v^{\ast})\right)\le0,$$

so $u=u^{\ast}$ and $v=v^{\ast}$. In an equilibrium agent 1 therefore keeps exactly $u^{\ast}(w)$ of asset 1.

## Step 2: when agent 2 can keep something
For agent 2

$$a=1+uw+w^2,\qquad e=u+w-\tfrac{23}{60},$$

$$\tfrac95 e-a=\tfrac14\left(u-\tfrac45\right)\left(u+\tfrac{22}{5}\right)-\left(w-\tfrac12\left(\tfrac95-u\right)\right)^2.$$

So if $u\lt\frac45$, agent 2 breaks the limit whenever it keeps anything.

## Step 3: no equilibrium
Suppose that there is one, with $w$ for agent 2 and $u=u^{\ast}(w)$ for agent 1.

*Case $u\ge\frac45$.* Let $w'=\frac12(\frac95-u)$. As $u\le1$, it lies between $\frac25$ and $\frac12$. By step 2 it meets the limit, and the own money there is $\frac u2+\frac{31}{60}\gt0$. If $w\ge\frac25$, then $u=\frac{9}{10}-\frac w2+t\lt\frac{7}{10}+\frac{1}{10}=\frac45$, which is not the case. So $w\lt\frac25\le w'$. The own money of agent 2 rises with the part it keeps. Hence $w'$ is strictly better for agent 2 than $w$, whether $w$ was allowed or not. This contradicts the equilibrium.

*Case $u\lt\frac45$.* If $w\gt0$, agent 2 breaks the limit by step 2 and has utility minus infinity, while selling all gives a finite number. If $w=0$, then $u=\frac{9}{10}+t\gt\frac45$, which is not the case. Both are contradictions.

So the game has no pure Nash equilibrium. $\blacksquare$
