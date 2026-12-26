# 8. How long errors last

What sets the life of an error, and what ends it?

Consensus in existing literature: *Open.* The lives of known errors have been measured case by case. We have found no study that says beforehand how long an error will last. Ours: a theory for one kind of mistake that everybody can see. One of its predictions was refuted by published figures.

Text: Written.

## The question

Some shares can be bought at home and in America, as a certificate that a bank gives out for the share and takes back for it. For 72 such pairs, between 1996 and 2013, one of the two could be sold for more than the other cost, on average 81 times a day. For the median pair this lasted 160 seconds (Rösch, a thesis, 2015). Royal Dutch and Shell were two shares as well. By contract they had the same claim on one group of firms, but neither could be turned into the other. From 1980 to 2002 they stood about 10 per cent apart from what the contract said, on average, and at times 36 (de Jong, Rosenthal and van Dijk, *Review of Finance*, 2009).

Everybody could see both gaps, so slowness to notice does not explain 22 years. A price is wrong here if it is away from what the stated information justifies: the expected value of what the claim will pay, discounted for time and for risk. The error is visible if that information is public, and hidden if only some people have it or could get it at a cost. The chapter asks what sets the life of an error, and what ends it. Its size is the subject of Chapter 7, because one change can make an error smaller and let it live longer.

## The short answer

An error ends when a corrector, somebody who trades against it, is paid, or when the push behind it runs dry. A corrector is paid by a day on which the value is handed over, by a right to exchange the thing for its value, by payments that come piece by piece, or by other people who come to the same view. Where one thing can be exchanged for the other at any time, published lives are seconds or days. Without such a right or a near day they run from days to longer than the whole sample. The field speaks of *convergence*, of *persistence* and of *slow-moving capital*. In no study that we read does anything measured beforehand tell how long an error will live.

What we bring is a theory for one kind of visible mistake, one that everybody knows and that fades by itself. We take the speed of the fading as given. More money against it makes the gap smaller or leaves it as it is. If money is short and their own caution holds the correctors back, the smaller gap takes longer to halve. If a limit on what they may hold does, it closes faster at the start. This is proved for a simplified equation, for correctors who borrow little, and that it is the right equation we have only worked out. Two predictions of the theory were held against published figures on closed-end funds. One was refuted, and the figures speak against the other too. A separate forecast, that lasting gaps are ended at a yearly chance that can be counted beforehand, failed for American closed-end funds, on weak evidence. No study that we found tells whether more money does this to real gaps.

## What research has found

- *Three different things are called a life.* The time until an error is gone, the time in which half of a departure from a usual level disappears, and what is left of a push after a while. In one study the discount of 462 American and Canadian closed-end funds has a half-life of about eight months, but it goes back to a discount of about 5 per cent (Flynn, working paper, 2005).
- *A right to the value can end an error.* A trust that held only Bitcoin sold at up to 49 per cent below the value of its coins. In January 2024 it became a fund that redeems its shares, and five weeks later the discount was 0.02 per cent (Grayscale, a filing of 2024). Most of the discount had gone before the right came.
- *A last day ends an error, but not always early.* In China some rights to sell a share were almost certain to be worth nothing. They went on trading at a price for 48 trading days on average, until their day came ([Xiong and Yu, 2011](https://doi.org/10.1257/aer.101.6.2723)).
- *Money can be slow.* On 1 October 1987 the median gap between the price of a firm and the offer to buy it was 3.3 per cent. After a proposed law had put takeovers in doubt and the market had crashed, it was 15.1. The gaps stayed wide for months after the market had recovered (Mitchell, Pedersen and Pulvino, *American Economic Review*, 2007). Part of the rise may have been a fair price for the doubt.
- *Published rules earn less.* For 97 rules for choosing American shares the gain was 58 per cent lower after they had been published ([McLean and Pontiff, 2016](https://doi.org/10.1111/jofi.12365); we read the abstract).
- *On whether more money ends a gap sooner, the printed models disagree.* In one, more capital makes the gap smaller and lets it live longer, as long as it is not enough to close it (Kondor, *Journal of Finance*, 2009). In another, more rivals close it faster (Oehmke, a draft, 2009).

A long gap is no proof of a long error. Some of the discount of the funds may be fair, since managers take fees, and where a law keeps two groups of buyers apart, each price may be right for its own group. The lives are uncertain too: for three pairs of twin shares the half-life was put at about half a year, and the same data could not rule out that the gaps never close (Froot and Dabora, *Journal of Financial Economics*, 1999).

## What we bring

These are results in models, some proved and some computed, and no human referee has examined the proofs. All numbers in the examples are invented.

Each result stands first in words and then, where a formula says more, in symbols. All but the last two are about visible errors.

### A known day narrows the room for an error

A thing pays 100 on a known day, nobody asks for interest or minds risk, and holding a bet costs 3.4 per cent of the price a year. Three years before the day nobody has a reason to act at any price between 90.3 and 110.7. One year before it the limits are 96.7 and 103.5, and on the day there is only 100. If nobody knows the day, and its chance is always the same, the limits do not shrink. It is a careful form of an old sum, and we claim no more for it (Tuckman and Vila, *Journal of Finance*, 1992; we read the abstract). It tells why a gap may stay, never why it is there. For real gaps the evidence is mixed.

In symbols, let the value $v$ be paid on a day that is $\tau$ years away, let $p$ be the price today, and let holding a position cost the share $h$ of its price a year. If nobody can gain by acting, then

$$
e^{-h\tau}\thinspace v\le p\le e^{h\tau}\thinspace v
$$

As $\tau$ falls to zero, both limits go to $v$. Also the other way: from every price between the two limits there is a path on which nobody gains. With $v=100$ and $h=0.034$ the limits are those above, at $\tau=3$ and at $\tau=1$. If nobody knows the day, and the payment comes at the rate $d$ a year, whatever else happens, the limits with $h\lt d$ are

$$
\frac{d}{d+h}\thinspace v\le p\le\frac{d}{d-h}\thinspace v
$$

They do not contain the time. With a payment once in four years on average, $d=0.25$, they are 88 and 116. With one in twenty-five years, $d=0.04$, they are 54 and 667. If $h\ge d$, there is no upper limit, and the lower one stays. That a contract without a fixed end has a finite price only while the cost of holding stays below the rate of payment is known for perpetual futures (Ackerer, Hugonnier and Jermann, *Mathematical Finance*; we used the working paper of 2024). If nothing is ever paid and nobody expects the value to change, every price can stand.

- *Conditions.* Everybody knows the value, or the best estimate of it, and correctors have any amount of money. Interest is zero, nobody minds risk, and the cost falls on what is bought and on what is sold short. If the day is unknown, the value is not expected to change, and the price is not expected to grow beyond every limit.
- *Where it fails.* With little money, or with fear of risk, the limits are wider.
- *Where.* Section 8.3.1. The proof is Theorem 3.1 in [*What helps*](../what-helps/background/what-helps.pdf).

### A push that runs dry

Let a push of 40 above 100 halve every two years, with the same cost, and let all know this. Correctors with any amount of money and no fear of risk take the price to 126 at once and leave after 3.8 years, when the gap is 10.9. From then on it fades as if nobody had ever worked at it. So a last part that takes years does not show an obstacle that one could remove. The sum is elementary. That waves of demand can ebb, and that correctors may trade against a fading error under a cost of holding, is old (De Long and others, 1990; Tuckman and Vila, 1992, abstract). In a brief search we did not find the size at which the last corrector goes home.

In symbols, let the gap without correctors be $\xi_t$ at the time $t$, and let it fade at the rate $\nu$ a year. The cost $h$ is that of the first result, but here $v$ is never paid out. If $0\lt h\lt\nu$, there is a size

$$
\xi^{\ast}=\frac{h\thinspace v}{\nu-h}
$$

at which the correctors go home. If the push begins above it, let $t^{\ast}$ be the time at which $\xi_t$ has fallen to $\xi^{\ast}$. Until then nobody gains at the price

$$
p_t=(v+\xi^{\ast})\thinspace e^{h(t^{\ast}-t)}
$$

and correctors are in the bet. From $t^{\ast}$ on nobody gains at $p_t=v+\xi_t$, and no corrector is there. In the example $\nu=\frac{\ln 2}{2}=0.347$, so $\xi^{\ast}=10.9$ and $t^{\ast}=3.8$, and the price at the start is 126. If the push begins at $\xi^{\ast}$ or below, nobody ever need come. The same is true at any size if $h\ge\nu$.

- *Conditions.* Everybody knows the value, which does not change, and how fast the push ebbs. The price gives way in proportion to what is left of the push less what correctors have sold. Correctors have any amount of money and no fear of risk.
- *Is it the only price?* For $0\lt h\lt\nu$ yes, if the price makes no jump after the start, correctors who stay in do not lose, and they do not push the price below the value. For $h\ge\nu$ we have shown only that an empty market is possible.
- *Where it fails.* A push that feeds on rising prices need not ebb at all until something stops it.
- *Where.* Section 8.3.2. The proof is Theorem 5.1 in [*What helps*](../what-helps/background/what-helps.pdf).

### Money and speed

A mistake of 30 points halves in 8.3 months by itself. Correctors fear risk, come and go as they like, and pay a bill only while they are in. They need the gap to shrink by a certain number of points a year, whatever its size, and a gap that shrinks more slowly draws nobody. With ample money the gap is 15.9 points at the start, and it takes 15.5 months to halve. Still more money changes nothing.

These correctors are others than those above: they mind risk, and their bill is a share of their wealth and not of the price. In symbols, let $f$ be the gap that would be there without correctors, as a share of the value. It fades by itself at the rate $\nu$ a year. Let $g$ be the gap that one sees. A corrector pays the share $\chi$ of their wealth a year while they are in, has the relative risk aversion $\gamma$, and news moves the bet by typically $w$ a year. The fall of the gap that just pays them, in a year, is

$$
q=w\sqrt{2\gamma\chi}
$$

With $w=0.25$, $\gamma=3$ and $\chi=0.01$ this is 0.061, or 6.1 points a year. The size of the gap is not in it. If money is ample, nobody comes as long as $f\le\frac{q}{\nu}$, and then $g=f$. For a larger mistake

$$
g=\frac{q}{\nu}\left(1+\ln\frac{\nu f}{q}\right)
$$

With $f=0.3$ and $\nu=1$ this is 0.159. As long as correctors are in, the gap loses $q$ a year, so in per cent of itself it closes more slowly than the mistake.

With less money the two signs of the short answer appear, as long as the mistake fades at a speed of its own, whatever the gap that people see. Where caution holds the correctors back, the gap takes longer to halve but reaches no given size later. Where a limit does, the quick start need not last, and the gap can halve later than if nobody had come. In symbols, let the correctors together own $K$, and let the others sell $A$ units more for each unit by which the price is higher. Put

$$
a=\frac{\nu K}{\gamma Aw^{2}},\qquad x=\frac{\nu f}{q}
$$

Without a limit on what they may hold, money is ample if

$$
a\ge x-1-\ln x
$$

which in the example is 2.31. If there is less, all are in, and more money makes the gap smaller and its rate of closing lower. In the simplified equation, described under "How sure", that rate is below $\nu$ whenever correctors are in. But if nobody may hold more than $b$ times their wealth, and all are at this limit, then

$$
g=f-\frac{bK}{A}
$$

and while $K$ stands still the gap closes at the rate $\nu\frac{f}{g}$, which is above $\nu$ and higher for a larger $K$. An example: if the mistake is 30 points and the correctors take away 10, the gap of 20 closes one and a half times as fast as the mistake fades, as long as the limit binds.

- *Conditions.* Everybody knows the mistake, which fades smoothly and never moves by chance, and no day or right closes the gap. The value is never handed over. Correctors are alike and small, borrow little, get no new money from outside and pay no fee for each unit held. In the formula for ample money there is no limit on what they may hold.
- *How sure.* The fall that pays and the gap with ample money are proved in the model. What is said of less money, and where ample money begins, is proved for a simplified equation, the one for correctors who borrow little. When all are in and no limit binds, it lets the gap fall by $\frac{\gamma w^{2}A}{K}(f-g)$ a year. It holds their wealth $K$ fixed while the gap closes and takes $w$ as the whole risk of the bet. So it leaves out what they gain and lose on the way, how their own losses move the price, and any thought of later chances. That it is the right equation for them we have worked out and not proved. If they borrow much, a gap can close faster than $\nu$ although no limit binds (computed for one kind of caution). The 15.5 months are computed from the formula.
- *Credit.* The rule by which they come is in substance in Gârleanu and Pedersen (*Journal of Finance*, 2018). That beyond a certain amount more money changes nothing was known (Gromb and Vayanos, *Journal of Financial Economics*, 2002, and *Journal of Finance*, 2018; Kondor, 2009). There the gap is then closed, and here a part is left. That a gap can become smaller and live longer at once was known too, for another reason (Kondor, 2009). That both signs can stand in one model we did not find in print, in a search in which most sources were read in passages only.
- *Where it fails.* The next result tells how this was held against figures and failed.
- *Where.* Section 8.3.5. The proofs are Propositions 5.1 and 5.2 and Theorems 6.1 and 7.1 in [*How long can a mistake last that everybody sees?*](background/how-long-can-a-mistake-last.pdf).

### The prediction that failed

This is no theorem, and it stays in words. By this theory a large gap should lose the same number of points a year whatever its size, where money is ample. Before we collected any figures we wrote down what would count: the yearly gain from betting on closing gaps should grow less than half in proportion to their size. For closed-end funds from 1985 to 2001 it grew more than in proportion: where the discount is 10 per cent larger, the gain is about 14 per cent larger (our arithmetic from the figures of Flynn, 2005, before the costs of trading). By our own rule the prediction is refuted for this kind of gap. The figures come from one working paper and leave out funds that were opened or wound up, and errors in the measured discount can make large gaps seem to close faster. The test also takes our rule together with our guess of what correctors ask for the risk, and cannot tell which of the two failed. But an excuse found afterwards counts for nothing, and the rule should not be put forward as a law of real gaps. This is Section 8.3.7.

### What a published half-life can show

If a gap depends only on a mistake that fades by itself, and the record is long and without errors, a reported half-life is never longer than that of the mistake. That no function of such a process fades more slowly than the process was known ([Gebelein, 1941](https://doi.org/10.1002/zamm.19410210604); [Lancaster, 1957](https://doi.org/10.1093/biomet/44.1-2.289); we have not opened these two). In the cases that we computed the two were nearly equal, except where the mistake moves far more than the news. So such a number shows how fast the mistake fades and barely sees the correctors' money. But real half-lives do change with what correctors are allowed to do, by the clearest comparison that we found, and that speaks against using this result for them.

In symbols, the gap is compared with itself a time $\ell$ earlier. If the slope of that regression is $\beta$, the reported rate is $r=-\frac{\ln\beta}{\ell}$ and the reported half-life is $\frac{\ln 2}{r}$. For a mistake that fades at the rate $\nu$ while normally distributed shocks keep moving it

$$
r\ge\nu
$$

for every $\ell\gt 0$, with equality only if the gap is proportional to the mistake. This limit is the known one. What we did not find in print is its use on gaps between prices, to say that such a number barely sees the correctors' money.

Real records are not like that. Errors in the measured gap make the reported half-life shorter, and in our computed example the more so the closer together the looks at the gap lie and the more money the correctors have. In symbols, if the errors are independent of the gap and from date to date and have the variance $\eta^{2}$, and $S$ is the variance of the gap itself, the reported rate rises by

$$
\frac{1}{\ell}\ln\left(1+\frac{\eta^{2}}{S}\right)
$$

More correctors make $S$ smaller, and the same errors then count for more.

- *Conditions.* The mistake has been moving for long, so that its law no longer changes. The gap is a function of the mistake alone, not constant, with a finite variance, and is measured from its mean.
- *Where it fails.* If correctors' wealth moves with their gains, the gap depends on that too. Then we have such a limit only for looks that lie far apart. In a short record the reported half-life is shorter as well.
- *Where.* Section 8.3.8. The proofs are Proposition 10.1 and the lines on errors after it in [*How long can a mistake last that everybody sees?*](background/how-long-can-a-mistake-last.pdf).

### Hidden errors when news lasts

If each trader knows only one part of a value, and the news lasts, one should not count on the error to settle at any size. An example: a value has nine parts, news moves the whole by 27 pounds in a typical year, and each trader is ahead of the price by one pound. From one year to the next the error typically changes by 9 pounds. Over 64 years it changes by 18, while the value has moved by 216. The two powers in the formula below are familiar from traders who learn a value that stays fixed from its prices (Vives, *Review of Economic Studies*, 1993); we did not find them before for an error that drifts away.

In symbols, let the value have $m$ independent parts of equal size. The price is the best estimate that the public can make from the total of all orders, with nothing taken off for risk. Nobody minds risk or foresees the news. Let news add variance to the value at the rate $\Sigma$. The means to trade are hired for good, a unit of them costs $k$ per unit of time, and trading twice as fast costs four times as much. People come until this pays no more, so that each trader is ahead of the price by $2k$ in mean squares. Let the news go away ever more slowly, with $m$, $\Sigma$ and $k$ held fixed. The mean square of the error then grows beyond every limit. The mean square of its change over a time $t$ tends to a finite number, which for long times $t$ is close to

$$
c\left((m-1)\thinspace 2k\right)^{\frac{2}{3}}(\Sigma t)^{\frac{1}{3}}
$$

in the sense that the ratio of the two tends to one. Here $c=2.24$ (exactly $\frac{3\sqrt{3}}{\pi}\Gamma(\frac{2}{3})$, with Euler's function $\Gamma$). With $m=9$, $2k=1$ and $\Sigma=27^{2}$ the root of this is 9 pounds for one year and 18 for 64. So the drift grows like the third root of the time in mean squares, and it has no end.

- *Conditions.* This is for many small traders who each do what pays them best, with equal means behind each part, for independent parts with normally distributed news that keeps trickling in, as a Brownian motion does, and for orders and prices that answer to news in proportion.
- *Where it stops.* The formula is for news that goes away ever more slowly. For news that never goes away we have shown only that no settled market of this form has a finite error, apart from one odd case that we could not exclude.
- *Where.* Section 8.3.9. The proofs are Theorems 6.2 and 6.3 in [*Hard to beat and still wrong*](../not-corrected/background/hard-to-beat-and-still-wrong.pdf).

### The way back is not the way there

This one is about hidden errors too, and a formula would add nothing. If correction has stopped because those who lose to the correctors foresaw their losses and left, a little less means to correct may not bring it back. They must return together. The evidence is against the use of this result. In the two real markets that we found in which a cause was taken away and correctors could be watched, correction was back within weeks. That those who pay for it had left was shown in neither, so the result is not refuted. That a cause can pass and its effect stay, *hysteresis*, had been shown for prices with another cause (Dow, Han and Sangiorgi, *Review of Financial Studies*, 2021; we read the authors' version of 2020). This is Section 8.3.10, from Section 11 of [*When correction stops*](../not-corrected/background/when-correction-stops.pdf).

## What the evidence says

Three results do badly. Large gaps do not lose the same number of points a year: that failed for closed-end funds before, and does badly for twin shares and index futures too. Published half-lives do change with what correctors are free to do, although we had said that they hardly would. And where a cause that kept correctors away was taken back, they returned within weeks, although we had said that they may stay away. No study that we found can tell whether more money makes a gap close faster or more slowly.

| Result | What published studies say |
|---|---|
| A known last day narrows the room for a visible error | *Mixed.* Gaps do narrow as a known day comes near. But far from the day many stood outside what cost times time allows, so cost alone does not set their size. |
| More correcting money, and the size and speed of a gap | *Cannot tell.* We did not find a study that changes the correctors' money from outside, follows the same gaps and prints their speed before and after. The nearest ones change rules. In most, freer correctors closed gaps faster: the usual view, and ours allows both. |
| Large gaps lose the same number of points a year, whatever their size | *Speaks against.* It failed for closed-end funds before. For twin shares and index futures the evidence is weaker and mostly points the same way. We found no study with the same loss in points at all sizes. |
| A gap that can end only at a stroke hardly moves while it is open | *Mixed.* In no study did the average gap grow steadily until the end, as two rivals would have it. But in two it closed well before, faster than we would expect. The one study in line with us was known to us beforehand. |
| A published half-life shows the fading of the mistake and hardly the correctors | *Speaks against.* Where the law kept correctors out, half-lives were four to forty-eight times as long, and outside the range where nobody could gain, two to six times. So such a number does see what correctors may do. Whether it sees their money no study tells. |
| Taking back the last change may not bring correction back | *Speaks against.* Against its use, and no refutation: in the two markets where a cause was taken away and correctors could be watched, they were back within weeks. Of a market that its payers had left we found no study. Nothing that we found supports the result. |
| Hidden errors under lasting news have no settled size | *Cannot be observed.* We know of no record of what all traders together knew on each day. |

Studies so far: speaks against 8, mixed 6, cannot tell 23, in line with it 1. A study that bears on two results is counted twice. What we expected was written down before the search, on 25 December 2026, 16:42:28 UTC. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).

## What is open

- Why a visible mistake fades, and how fast. We know of no market for which it has been measured.
- The chance that an error of a given size ends, by its age. A count of past ends foretold the later ones badly: American closed-end funds were opened or wound up about 40 times from 1996 to 2002, where the years before had foretold 16. The evidence is weak: with the years divided at 1992 it is 44 where 32 were foretold, and for German firms with two classes of share the count did well (Section 8.4).
- A forecast of a life, from inputs measured apart from the price.
- How fast correcting money arrives, and whether more of it has made a real gap end sooner or later.
- What closed most of the gap between Palm and 3Com, and what pulls twin shares together.
- Whether correction of an error that everybody can see stops by itself in any real market. In a model of ours it can, if people give up a mistake after a large fall of the price and not after a small one, which has not been measured, as far as we found. Three laboratory studies speak against the use of this result: where it was made easier to bet against a price that was too high, the overpricing tended to end sooner, not later ([Chapter 6](../not-corrected/README.md)). They do not show what made people give up their mistake. The result does not touch the mistakes of this chapter, which fade whatever the price does. In a simulated model of others, with no bill and no new shocks, correction can stop as well, if those who go by value do not feel safer as the gap widens (De Grauwe and Grimaldi, working paper, 2004).
- How much of a push stays for good.
- How long a market waits for correction to return, and what sets off the return.
- How long errors last that are part visible and part hidden.
- A test of the rest. Two predictions were held against figures, both for the same funds. One was refuted: that a large gap loses the same number of points a year whatever its size. The other said that the yearly gain is at most 0.45 times the yearly risk of the bet. It was between 1.2 and 1.9 times, before the costs of trading. By the rule that we had written down, this counts as refuted only if two kinds of gap show it, and we found figures for one. So the prediction stands by the letter, and the figures speak against it.

## What is in the chapter

| Part | What it tells |
|---|---|
| 8.1 The question | Minutes or years, three things called a life, a table of published lives, and the markets of the examples. |
| 8.2.1 What ended the errors that ended | Rights to exchange, last days and new supply. |
| 8.2.2 How long a push lasts | What is left of the price move after a large order. |
| 8.2.4 Rules that stop working | How long published rules for choosing shares went on earning. |
| 8.2.5 Slow-moving capital | The printed models of the pace, sorted by what they limit. |
| 8.3.1 A day, a chance of a day, or none | How a day of payment sets the room for an error. The next part has a push that runs dry. |
| 8.3.3 Palm, week by week | One famous gap followed from its opening to its end, and why what closed most of it is open. |
| 8.3.5 Money and speed | How correcting money changes the size and the life of a mistake that fades. |
| 8.3.7 A prediction that failed | The test on closed-end funds. The next part is on published half-lives. |
| 8.3.9 News that never goes away | Hidden errors that need not settle. The next part asks how correction starts again. |
| 8.4 What the evidence says about our results | Published studies held against seven results of the chapter: they speak against three, are mixed on two and cannot tell on one, and one cannot be observed. |
| 8.5 What is open | What the chapter leaves open, and its answer in a few lines. |

The text is [how-long-errors-last.pdf](how-long-errors-last.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`.

## What changed last

Edition v53.8, 25 December 2026. We searched a second time for studies on our result about taking back the last change. One study was added. It cannot tell, and the studies still speak against the use of that result.

## Background texts

The proofs and further detail stand in these texts.

| Part | From |
|---|---|
| The question | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 6.1; [*The same thing at two prices*](../seeing-wrong/background/the-same-thing-at-two-prices.pdf), in Section 7 the part "What has been measured"; [*Absurd prices*](../going-wrong/background/absurd-prices.pdf), Section 5.6 |
| Known: what ended the errors that did end | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 5.4; [*Absurd prices*](../going-wrong/background/absurd-prices.pdf), Sections 5.2 to 5.5, and in Section 5 the part "How firm"; [*The same thing at two prices*](../seeing-wrong/background/the-same-thing-at-two-prices.pdf), in Section 2 the parts "What closes the gap" and "A share listed abroad, and two classes of one share", and in Section 4 the parts "What shortens a discount" and "Traded funds with a creation right", and in Section 7 the part "Where the mistake itself fades"; [*Whose money corrects a price?*](../what-keeps-right/background/whose-money-corrects-a-price.pdf), in Section 3 the part "How fast does money come back?", and in Section 8 the parts "Selling short brings the truth forward" and "Changing the claim" |
| Known: how long a push lasts | [*What trading does to a price*](../going-wrong/background/what-trading-does-to-a-price.pdf), Sections 3.1 and 3.2, 3.5, 4.3; [*Who wins, and what can be seen from outside*](../who-pays/background/who-wins.pdf), in Section 12 the part "Published lives of pushes" |
| Known: models of the pace | [*The same thing at two prices*](../seeing-wrong/background/the-same-thing-at-two-prices.pdf), in Section 7 the parts "What theory says" and "The sign of more money" |
| What we add: being paid, and a push that ebbs | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Sections 6.2 to 6.5; [*What helps*](../what-helps/background/what-helps.pdf), Sections 3, 5, 6.2 to 6.4 |
| What we add: the life of a mistake that everybody can see | [*How long can a mistake last that everybody sees?*](background/how-long-can-a-mistake-last.pdf), Sections 1.1 and 1.2, 2.1 to 2.3, 3, 5.2, 6, 7.2 and 7.3, 7.6, 8 and 9 |
| What we add: what a published half-life can show | [*How long can a mistake last that everybody sees?*](background/how-long-can-a-mistake-last.pdf), Section 10; [*The same thing at two prices*](../seeing-wrong/background/the-same-thing-at-two-prices.pdf), Section 9.3 |
| What we add: hidden errors over time | [*Hard to beat and still wrong*](../not-corrected/background/hard-to-beat-and-still-wrong.pdf), Section 6; [*When correction stops*](../not-corrected/background/when-correction-stops.pdf), Sections 11, 12.2 |
| A prediction that was refuted, and what is not shown | [*How long can a mistake last that everybody sees?*](background/how-long-can-a-mistake-last.pdf), Sections 11.1, 12.2 |
| What we add: how many must come back | [*Results kept from the workshop*](../../findings/from-the-works/results-kept-from-the-workshop.pdf), Section 16.3 |
| What we add: what can end a mistake that wins its own believers, and why it can come back | [*What ends a mistake that feeds itself?*](background/what-ends-a-mistake-that-feeds-itself.pdf) (new in v53.10; goes with [*When does a wrong price last?*](../not-corrected/background/when-does-a-wrong-price-last.pdf)) |

Longer versions and extra detail are in `background/`. To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
