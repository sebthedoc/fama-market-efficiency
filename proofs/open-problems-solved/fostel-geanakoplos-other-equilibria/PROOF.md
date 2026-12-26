# Two separating equilibria in a model of emerging economies

The question is footnote 30 on page 1241 of Ana Fostel and John Geanakoplos, Leverage Cycles and the Anxious Economy, American Economic Review 98(4), 2008. The Lean file is [Main.lean](Main.lean). This text gives the same proof in words. The last two sections are on paper only.

## The economy

Assets are sold now, at date 1. At date 2 there are two states, each with the chance $\frac{1}{2}$. Nobody discounts. One unit of the good asset pays $2$ and one unit of the bad asset pays $1$, in both states.

*Countries.* The mass of good countries is $1$, that of bad ones $\frac{1}{100}$. Each has one unit of its own asset, nothing to consume now and $1$ later. The utility at each date is

$$
u(x)=24x-\frac{1}{x+1/500}.
$$

It rises, it is strictly concave, and it has no upper bound. A country chooses one quantity $z$ to sell, between $0$ and $1$, at the price $\pi(z)$ for a unit. A good country then has the utility $W_G(x,z)=u(x)+u(3-2z)$ and a bad one $W_B(x,z)=u(x)+u(2-z)$, with $x=z\pi(z)$.

*Investors.* They have the utility $v(x)=-\frac{1}{3(x+1/100)^3}$, so $v'(x)=(x+\frac{1}{100})^{-4}$. They own $\frac{3}{10}$ now, $\frac{1}{50}$ later, and $\frac{1}{100}$ of each asset. They may lend or borrow. What they promise to pay back may not exceed what their assets will pay. They cannot sell short.

*Separating equilibrium* (page 1241 and footnote 31). Good countries sell $z_G$ and bad ones $z_B$ with $z_G\lt z_B$. Given what is sold, investors choose best and markets clear. The prices of assets sold in the amounts $z_G$ and $z_B$ are $\pi(z_G)$ and $\pi(z_B)$. No country gains by another quantity. At quantities that nobody chooses, footnote 31 sets the price: for $z\lt z_G$ it makes the good type indifferent between $z$ and $z_G$, and for $z\ge z_G$ it makes the bad type indifferent between $z$ and $z_B$.

*Theorem.* This economy has two separating equilibria with $z_B=1$. In one $z_G$ lies between $0.31$ and $0.32$, in the other between $0.36$ and $0.37$. The prices, the interest rate and the consumption are different in the two.

## Step 1: what investors pay when the amounts are given

Let $R$ be what one unit lent brings back. Let $p_G$ and $p_B$ be the prices of the two assets. Investors hold a positive amount of both, and in the end nobody borrows, because all investors are alike. So the collateral does not bind. Lending and holding an asset then have to bring the same, which gives

$$
p_G=\frac{2}{R},\qquad p_B=\frac{1}{R}.
$$

The assets sold will pay $S=2z_G+\frac{z_B}{100}$ in all. In equilibrium investors consume

$$
x_1=\frac{3}{10}-\frac{S}{R}\quad\text{now and}\quad x_2=\frac{1}{20}+S\quad\text{later},
$$

where $\frac{1}{20}=\frac{1}{50}+\frac{2}{100}+\frac{1}{100}$. This is best for them if $v'(x_1)=Rv'(x_2)$, that is

$$
R\left(\frac{31}{100}-\frac{S}{R}\right)^4=\left(\frac{6}{100}+S\right)^4.\qquad(1)
$$

*It is best among all plans.* Multiply the budget for date 1 by $R$ and add the average of the budgets for date 2. The assets and the loans drop out, and what is left is

$$
Rc_1+\frac{c_U+c_D}{2}\le Rx_1+x_2
$$

for every plan $(c_1,c_U,c_D)$ that the investor can afford. Since $v$ is concave,

$$
v(c_1)+\frac{v(c_U)+v(c_D)}{2}\le v(x_1)+v(x_2)+v'(x_2)\left(R(c_1-x_1)+\frac{c_U+c_D}{2}-x_2\right)\le v(x_1)+v(x_2).
$$

*There is one solution.* For $R\gt\frac{S}{31/100}$ both factors on the left of (1) are positive. The first rises with $R$ and the second does not fall, so the left side rises from $0$ without bound. Equation (1) has exactly one solution $R$, and it moves continuously with $z_G$. Investors cannot consume $0$ now. That would mean $R\le\frac{2.01}{0.3}=6.7$, while $v'(0)=10^8$ is far above $6.7v'(x_2)$, so they would rather consume a little more now and less later. Hence for given amounts the prices are unique. The two equilibria do not come from the investors alone.

## Step 2: two amounts at which bad countries do not pose as good ones

Put $z_B=1$, and let $R(z)$ be the solution of (1) for $z_G=z$. A bad country that sells $z$ at the good price gets $\frac{2z}{R(z)}$ now. If it sells everything at the bad price, it gets $\frac{1}{R(z)}$. The difference in utility is

$$
\Delta(z)=u\left(\frac{2z}{R(z)}\right)+u(2-z)-u\left(\frac{1}{R(z)}\right)-u(1).
$$

In a separating equilibrium with $z_B=1$ it has to be $0$ at $z=z_G$. The signs can be found with fractions alone. Equation (1) puts $R(z)$ between two numbers that differ by $\frac{1}{10000}$. Since $u$ rises, these bounds give bounds for $\Delta(z)$:

| $z$ | $R(z)$ lies between | $\Delta(z)$ lies between |
|---|---|---|
| $0.31$ | $31.9295$ and $31.9296$ | $0.003$ and $0.005$ |
| $0.32$ | $35.1827$ and $35.1828$ | $-0.181$ and $-0.179$ |
| $0.36$ | $50.9619$ and $50.9620$ | $-0.139$ and $-0.137$ |
| $0.37$ | $55.6762$ and $55.6763$ | $0.093$ and $0.094$ |

The function $\Delta$ is continuous. So it is $0$ somewhere between $0.31$ and $0.32$ and again between $0.36$ and $0.37$. Computed values are:

| | $z_G$ | $R$ | $p_G$ | $p_B$ | $x_1$ | $x_2$ |
|---|---|---|---|---|---|---|
| first | $0.310186$ | $31.9879$ | $0.062524$ | $0.031262$ | $0.280293$ | $0.680373$ |
| second | $0.366433$ | $53.9565$ | $0.037067$ | $0.018533$ | $0.286232$ | $0.792866$ |

## Step 3: no country gains by another quantity

Take one of the two amounts $z_G$, with its $R$.

*Selling more costs a good country more.* The slope $u'$ is always at least $24$, and at $x\ge1$ it is at most $24+1=25$. Let $z_1\lt z_2$. By selling $z_2$ instead of $z_1$ a good country loses at date 2

$$
C_G=u(3-2z_1)-u(3-2z_2)\ge48(z_2-z_1),
$$

and a bad country loses

$$
C_B=u(2-z_1)-u(2-z_2)\le25(z_2-z_1).
$$

So $C_G\gt C_B$.

*The prices of footnote 31 exist.* In both equilibria the good and the bad country are better off than with no sale by more than $400$, since $u(0)=-500$ and what they get now lifts $u$ above $-65$. The utility $u$ rises continuously from $u(0)$ without bound. So for each $z$ in $(0,1]$ there is exactly one amount $x\gt0$ that makes the type named in footnote 31 indifferent. The price is $\pi(z)=\frac{x}{z}$. It gives $p_B$ at $z=1$ and, because $\Delta(z_G)=0$, it gives $p_G$ at $z_G$.

*Bad countries.* For $z\ge z_G$ they are indifferent between $z$ and $1$. For $0\lt z\lt z_G$ the price makes the good type indifferent, so $u(z\pi(z))=u(z_Gp_G)-C_G$ with $z_1=z$ and $z_2=z_G$. A bad country then gets

$$
W_B(z\pi(z),z)=W_B(z_Gp_G,z_G)-C_G+C_B\lt W_B(z_Gp_G,z_G)=W_B(p_B,1).
$$

*Good countries.* For $z\lt z_G$ they are indifferent between $z$ and $z_G$. For $z\gt z_G$ the bad type is indifferent, so $u(z\pi(z))=u(z_Gp_G)+C_B$ with $z_1=z_G$ and $z_2=z$, and

$$
W_G(z\pi(z),z)=W_G(z_Gp_G,z_G)+C_B-C_G\lt W_G(z_Gp_G,z_G).
$$

Selling nothing is worse for both by more than $400$. So no country gains by another quantity, and with Step 1 both amounts give a separating equilibrium. In the first $R\lt36$ and in the second $R\gt50$, so prices, interest rate and consumption differ. $\blacksquare$

## The refinement (on paper only)

Dubey and Geanakoplos (2002) look at what happens when an outside seller offers a tiny amount of a very good asset at each quantity that nobody chooses, and the tiny amounts go to $0$. We take finitely many allowed quantities, with $z_G$ and $1$ among them.

*Below* $z_G$ only the outside seller is there, so the price becomes $p_G$. Neither type wants to sell less than $z_G$ at this price. For a good country, $u(zp_G)+u(3-2z)$ is concave in $z$ and still rises at $z_G$, with the slope $p_Gu'(z_Gp_G)-2u'(3-2z_G)$. The slope is about $90$ in the first equilibrium and $105$ in the second. For a bad country the claim follows from $C_G\gt C_B$.

*Between* $z_G$ and $1$ the price of footnote 31 lies strictly between $p_B$ and $p_G$. If it were $p_B$ or less, a bad country would strictly prefer to sell everything: $u(zp_B)+u(2-z)$ is concave in $z$ and still rises at $z=1$, with the slope $p_Bu'(p_B)-u'(1)$, about $4.0$ in the first equilibrium and $19.4$ in the second. If it were $p_G$ or more, a bad country would do better than at $1$. The reason is that $u(zp_G)+u(2-z)$ is concave in $z$, equals the equilibrium utility at $z_G$, and is higher at $z=1$. A price between the two is the right one for a mix of the outside seller's good asset and the asset of a few bad countries. Bad countries are indifferent, so a few of them can move there. Let their number go to $0$ and choose the outside seller's amount to match.

*The active quantities.* The tiny amounts shift equation (1) a little. The slope of $\Delta$ is about $-21.7$ at the first solution and $24.5$ at the second. Neither is $0$, so there is a solution of the disturbed equations close to each. The disturbed equilibria go to ours, and so both survive.

## Remarks (on paper or by computation only)

*A third solution.* There is one more solution of $\Delta(z)=0$, near $z=0.0727$ with $R$ about $1.392$. By the printed definition it is a separating equilibrium as well. The refinement excludes it. There a bad country that sells everything at $p_B$ would rather sell a little less: the slope $\frac{u'(1/R)}{R}-u'(1)$ is about $-6.4$.

*A second example.* In the theorem the deliveries are certain and nobody borrows. In another economy the good asset pays $\frac{21}{10}$ or $\frac{19}{10}$ and the bad one $\frac{16}{15}$ or $\frac{14}{15}$. There are two kinds of investors, one kind borrows from the other, and the collateral binds. It has two separating equilibria too, with $z_G$ about $0.329$ and $0.344$. It was checked on paper and by two programs that were written independently, to $60$ digits. It is not in Lean. The same holds for all economies close enough to it, but the margin is small: raising the endowment of an investor by about $0.00016$ from $0.3$ can be too much.

*Pooling.* Nothing here settles whether both types can sell the same amount in an equilibrium.
