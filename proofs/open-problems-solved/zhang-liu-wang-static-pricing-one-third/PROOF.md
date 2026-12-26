# Static prices always earn more than one third of the surplus

Question of Zhang, Liu and Wang, Pricing Information in Search with Nonobligatory Inspection, arXiv 2610.34369, version 1, Section 4.3, page 12, and Section 6, page 14. The file `Main.lean` proves the theorem. The text below is a shorter version of the same argument, with slightly different numbers at the end. Lemmas 1 and 2, the lists 1 and 2, the free first report for $t\le s$, the split (2) and the bounds (1) are from the paper; list 3 changes a list of the paper, and lists 4 to 6 are new.

## Setting
There are $n\ge2$ independent alternatives. $X_i$ is $h_i$ with the chance $\theta_i$ and $l_i$ otherwise, $0\le l_i\le h_i$, with the mean $\mu_i$. Order them so that $\mu_1\ge\mu_2\ge\dots\ge\mu_n$. The buyer pays $p_i$ to see $X_i$, may stop at any time, and then takes the best value seen, or an alternative not inspected, which is worth its mean, or nothing. Among best plans the buyer takes one that is best for the seller. So the revenue $R(p)$ is at least that of *any* best plan. A report with a price above all $h_i$ is never bought; we call it withheld. A free report can always be read first without loss.

Write $y^+=\max(y,0)$ and

$$m=\mu_1,\quad t=\mu_2,\quad s=l_1,\quad a=1-\theta_1,\quad Y=\max_{i\ge2}X_i,\quad Z=\max_{i\ge3}X_i,$$

with $Z=0$ for $n=2$. The surplus is $\Delta=E\max_iX_i-m$. We may assume $\Delta\gt0$.

*Theorem.* There are prices with $R(p)\ge\frac{1003}{3000}\Delta$.

Let $v_1(y)=E\max(X_1,y)-\max(m,y)$ and $v_2(y)=E\max(X_2,y)-\max(t,y)$. These are the values of a report beside a sure $y$. For $s\le y\le m$ we have $v_1(y)=a(y-s)$, above $m$ it falls, and below $s$ it is zero. So

$$v_1(y)\le a(y-s)^+,\qquad v_1(y')\le v_1(y)+a(y'-y)\quad\text{for }y\le y'.\qquad(1)$$

As $E\max(X_1,y)-m=v_1(y)+(y-m)^+$, the surplus splits into

$$\Delta=B+E v_1(Y),\qquad B=E(Y-m)^+.\qquad(2)$$

## Two lemmas on selling
*Lemma 1.* Let the buyer hold a sure value $c$, let all alternatives that are left have means of at most $c$, and let each have the price $E(X_i-c)^+$. Then the best utility is $c$, and the revenue is at least $E(\max_iX_i-c)^+$.

*Proof.* At the end a plan has at most $c$ plus the sum of $(X_i-c)^+$ over the inspected $i$, and each term has the mean $p_i$. So the utility is at most $c$. The plan that inspects in the order of falling $h_i$ and stops at the first value above $c$ gets exactly $c$. It ends with $\max(c,\max_iX_i)$, so its payments have the mean $E\max(c,\max_iX_i)-c$. $\blacksquare$

*Lemma 2.* Let $s\lt c\le m$. Let the buyer hold a sure value $c$, or an alternative with the mean $c$ whose report is withheld. Let alternative $1$ be left with the price $a(c-s)$, and let the others have means of at most $c$ and prices $E(X_i-c)^+$. Then the best utility is $m$, and the revenue is at least $a(c-s)+aE(\max_iX_i-c)^+$, where the maximum is over the others.

*Proof.* As $m\ge c\gt s$, we have $\theta_1\gt0$. Choose $g$ with $\theta_1(h_1-g)=a(c-s)$. Then $g\ge c$ and $E\max(\min(X_1,g),c)=\theta_1g+ac=m$. A plan that does not inspect $1$ ends with at most $m$, and one that does with at most $\max(\min(X_1,g),c)+(X_1-g)^+$, in both cases plus the sum of $(X_i-c)^+$ over the other inspected ones. The means of the terms with a plus are the prices. Whether $1$ is inspected is decided before $X_1$ is seen. So the utility is at most $m$. The plan that inspects $1$ first, stops at $h_1$ and otherwise goes on as in Lemma 1 has the utility $\theta_1h_1+ac-a(c-s)=m$. Its revenue is the one stated. $\blacksquare$

## The price lists
*List 1.* Withhold report $1$ and put $p_i=E(X_i-m)^+$ for $i\ge2$. By Lemma 1 with $c=m$ it earns at least $B$.

*If $t\le s$, two lists are enough.* Make report $1$ free and put $p_i=E(X_i-s)^+$ for $i\ge2$. If $X_1=s$, Lemma 1 with $c=s$ gives $E(Y-s)^+$. So this earns at least $aE(Y-s)^+\ge Ev_1(Y)$ by (1). By (2) one of the two lists earns at least $\frac{\Delta}{2}$. From now on let $t\gt s$.

*List 2.* Withhold report $2$, put $p_1=a(t-s)$ and $p_i=E(X_i-t)^+$ for $i\ge3$. By Lemma 2 with $c=t$ it earns at least

$$C=C_0+C_Z,\qquad C_0=a(t-s),\qquad C_Z=aE(Z-t)^+.$$

*List 3.* Make report $2$ free and put $p_1=v_1(h_2)$ and $p_i=E(X_i-h_2)^+$ for $i\ge3$. It earns at least

$$F=\theta_2\left(v_1(h_2)+aE(Z-h_2)^+\right).$$

For let $X_2=h_2$. Then $h_2\ge t\gt s$. If $h_2\le m$, use Lemma 2 with $c=h_2$. If $m\lt h_2\le h_1$, then $p_1=E(X_1-h_2)^+$, and the plan of Lemma 1 that inspects $1$ first is a best one. If $h_2\gt h_1$, then $v_1(h_2)=0$, and Lemma 1 applies.

*List 4.* Let $B_Z=E(Z-m)^+$ and $D=\theta_2v_1(h_2)$. Suppose $h_2\le h_1$ and $v_1(h_2)\ge B_Z$. Make report $2$ free and put $p_1=v_1(h_2)$ and $p_i=E(X_i-m)^+$ for $i\ge3$. It earns at least $D+(1-\theta_2)B_Z$. The proof is in the next section.

*Lists 5 and 6.* Suppose $m\lt h_2\le h_1$. Make report $1$ free, put $p_2=v_2(r)$ and withhold the others or make some of them free. They come below.

## Proof for List 4
Look at the moments at which $1$ is not inspected yet, the best value seen is $b$, and a set $K$ of alternatives $i\ge3$ is left. Let $U$ be the best utility from there on, and $B_K=E(\max_{i\in K}X_i-m)^+\le B_Z\le p_1$.

(a) *If $b\ge m$, then $U=b+(v_1(b)-p_1)^+$.* A plan ends with at most $b$, or with $\max(X_1,b)$ if it inspects $1$, plus the sum of $(X_i-b)^+$, whose means are at most the prices. If $v_1(b)\gt p_1$, every best plan inspects $1$ for certain, and the revenue is at least $p_1$. If $v_1(b)=p_1$, inspecting $1$ at once is a best plan, and the revenue is again at least $p_1$.

(b) *If $b\le m$, the revenue is at least $B_K$.* We use induction on the size of $K$. Free reports in $K$ can be read first; they have $h_i\le m$ or $\theta_i=0$, so $b\le m$ and $B_K$ stay. If $U=m$, the plan of Lemma 1 with the uninspected $1$ as the sure $m$ is a best one and earns $B_K$. Let $U\gt m$. Then a best plan does not stop. If it begins with $1$, it earns at least $p_1\ge B_K$. Let it begin with $i$ in $K$, where $h_i\gt m$. The low value of $i$ leads to a utility of at most $U$, since an uninspected $i$ is worth at least $l_i$. If $v_1(h_i)\le p_1$, the high value leads to $h_i$ by (a), and

$$U\le-\theta_i(h_i-m)+\theta_ih_i+(1-\theta_i)U,$$

so $U\le m$, which is not so. Hence $v_1(h_i)\gt p_1$, and by (a) the revenue after the high value is at least $p_1$. With the induction the revenue is at least

$$p_i+\theta_ip_1+(1-\theta_i)B_{K'}\ge p_i+B_{K'}\ge B_K,$$

where $K'$ is $K$ without $i$.

(c) *If $h_2\le b\le m$, the revenue is at least $p_1$.* As $v_1$ rises up to $m$, $v_1(b)\ge p_1$, so inspecting $1$ and stopping has a utility of at least $m$. If $U=m$, to begin with $1$ is a best plan. If $U\gt m$, argue as in (b): the plan begins with $1$, or with an $i$ after whose high value the revenue is at least $p_1$, and after the low value the same holds by induction.

If $X_2=h_2$, the revenue is at least $p_1$, by (a) for $h_2\gt m$, where $v_1(h_2)=p_1$, and by (c) for $h_2\le m$. If $X_2=l_2\le t\le m$, it is at least $B_Z$ by (b). Together this is $D+(1-\theta_2)B_Z$. $\blacksquare$

## All cases but one
If $X_2=l_2$, then $v_1(Y)\le a(t-s)+a(Z-t)^+$, and if $X_2=h_2$, then $v_1(Y)\le v_1(h_2)+a(Z-h_2)^+$, both by (1). So

$$\Delta\le B+(1-\theta_2)C+F,\qquad\Delta\le B+C+D.\qquad(3)$$

- If $\theta_2\ge\frac{1}{3}$, one of the lists 1, 2, 3 earns at least $\frac{\Delta}{3-\theta_2}\ge\frac{3}{8}\Delta$.
- If $h_2\gt h_1$, then $D=0$, and one of the lists 1, 2 earns at least $\frac{\Delta}{2}$.
- If $\theta_2\lt\frac{1}{3}$ and $v_1(h_2)\lt B_Z$, then $D\le\theta_2B$, as $B_Z\le B$. So $\Delta\le(1+\theta_2)B+C$, and one of the lists 1, 2 earns at least $\frac{3}{7}\Delta$.
- If $\theta_2\lt\frac{1}{3}$, $h_2\le m$ and $v_1(h_2)\ge B_Z$, then $B_Z=B$, and (3) gives $\Delta\le\theta_2B+C+(D+(1-\theta_2)B_Z)$. One of the lists 1, 2, 4 earns at least $\frac{3}{7}\Delta$.

There remains the case

$$t\gt s,\qquad\theta_2\lt\frac{1}{3},\qquad m\lt h_2\le h_1,\qquad v_1(h_2)\ge B_Z.\qquad(4)$$

## The new price lists
Let (4) hold and put $B_2=\theta_2(h_2-m)$. Since $E\max(X_1,h_2)-m=a(h_2-s)$,

$$B_2+D=a\theta_2(h_2-s).\qquad(5)$$

*List 5.* Report $1$ is free, $p_2=v_2(s)$, and the others are withheld. If $X_1=s$, stopping gives $t$. Buying report $2$ gives at least $E\max(X_2,s)-p_2=t$. So buying is a best plan, and the list earns at least $av_2(s)$. If $l_2\le s$, then $v_2(s)=\theta_2(h_2-s)-(t-s)$, and with (5)

$$av_2(s)=B_2+D-C_0.\qquad(6)$$

If $l_2\gt s$, then $t-s\ge\theta_2(h_2-s)$, so $B_2+D\le C_0$.

*List 6.* Let $l_2\le s$, $r=\frac{s+t}{2}$ and $w=\min(2t-s,h_2)$. Report $1$ is free, and so are the reports $i\ge3$ with $h_i\le w$ or $l_i\ge r$. The other $i\ge3$ are withheld, and $p_2=v_2(r)$. Let $q$ be the chance of $r\le Z\le w$. If this happens, the alternative with the value $Z$ has a free report, and the best free value among $i\ge3$ is $Z$. If also $X_1=s$, the buyer holds $b=Z$ between $r$ and $w$. Then buying report $2$ is a best plan if $v_2(b)\ge v_2(r)$.

- For $r\le b\le t$ this holds, since $v_2(b)=(1-\theta_2)(b-l_2)$ rises.
- For $t\le b\le w$ we have $v_2(b)=\theta_2(h_2-b)\ge v_2(t)-\theta_2(t-s)$, and $v_2(r)=v_2(t)-\frac{1-\theta_2}{2}(t-s)$. As $\theta_2\lt\frac{1}{3}$, $\theta_2\le\frac{1-\theta_2}{2}$.

So the list earns at least $aqv_2(r)$, and

$$av_2(r)=B_2+D-\frac{1+\theta_2}{2}C_0\ge B_2+D-\frac{2}{3}C_0.\qquad(7)$$

*A finer bound for the surplus.* Let $l_2\le s$. If $X_2=l_2$, then $v_1(Y)=v_1(Z)$, as $v_1$ is zero up to $s$. If $X_2=h_2\gt m$, then $v_1(Y)\le v_1(h_2)$, as $v_1$ falls above $m$. So $\Delta\le B+D+Ev_1(Z)$. For $Z$ there are these cases:

- $Z\lt r$: $v_1(Z)\le a(r-s)=\frac{C_0}{2}$;
- $r\le Z\le w$: $v_1(Z)\le C_0+a(Z-t)^+$;
- $Z\gt2t-s$: $v_1(Z)\le a(t-s)+a(Z-t)\le2a(Z-t)^+$;
- $Z\gt h_2$: $v_1(Z)\le v_1(h_2)$.

The chance of $Z\gt h_2$ is at most $\frac{B_Z}{h_2-m}=\frac{\theta_2B_Z}{B_2}$, if $\theta_2\gt0$. So

$$\Delta\le B+D+\frac{C_0}{2}(1+q)+2C_Z+\frac{B_ZD}{B_2}.\qquad(8)$$

## The end
Let (4) hold, take $\Delta=1$, and suppose that every list earns less than $\kappa=\frac{1003}{3000}$. By lists 1, 2 and 4, $B$, $C$ and $D$ are below $\kappa$. So by (3) each of them is above $1-2\kappa=\frac{994}{3000}$.

- By list 4, $\frac{2}{3}B_Z\lt\kappa-D\lt\frac{9}{3000}$, so $B_Z\lt0.0045$.
- $B\le B_2+B_Z$, so $B_2\gt0.3268$. In particular $\theta_2\gt0$.
- $B_2+D\gt0.6581$. This is more than $C\ge C_0$. So $l_2\le s$.
- By list 5 and (6), $C_0\gt0.6581-0.3344=0.3237$. So $C_Z=C-C_0\lt0.0107$.
- By (7) and $C_0\lt0.3344$, $av_2(r)\gt0.6581-0.2230=0.4351$. By list 6, $q\lt\frac{0.3344}{0.4351}\lt0.769$.

In (8) the number $C_0$ has a factor below $0.885$, and $C_Z$ has the factor $2$. As $C_0+C_Z\lt0.3344$, the two terms together are at most $0.885\cdot0.3344+(2-0.885)\cdot0.0107\lt0.3080$. The last term is below $\frac{0.0045\cdot0.3344}{0.3268}\lt0.0047$. So

$$1\lt2\cdot0.3344+0.3080+0.0047=0.9815,$$

which is false. So one of the lists earns at least $\frac{1003}{3000}\Delta$. $\blacksquare$
