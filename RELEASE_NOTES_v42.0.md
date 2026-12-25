# The Price of Being Right, edition v42.0 (25 December 2026)

A new text of 71 pages, *How wrong can a price be?*, with 43 pages of appendices, is the place to start. It asks why
a price can become absurd, what keeps it there, and what brings it back. The book (1317 pages, also in nine parts),
the core text (90 pages) and the new results (219 pages) are attached below (with corrections in the book, the core text and the new results, see below); their file names keep the
versions in which they last changed.

Added, in `how-wrong/`:

- A text of 71 pages, *How wrong can a price be?*: why a price can become absurd, what keeps it there, and what
  brings it back. It is the place to start.
- Its appendices, 43 pages, with full statements and proofs: when the mistakes of a crowd cancel and when they do
  not; open competition among those who correct; knowledge held in parts; two conversions of published data into
  a measure of how alike mistakes are; what a corrector is paid; and when correction stops.
- A claims register of the text (`how-wrong/claims.json`: known, ours, argued, open).
- Check scripts with their expected output, among them one that redoes the data conversions of the appendices from
  the published tables and the public forecaster file.
- Six companion works and a record (sources and check scripts in `how-wrong/works/`):

  - [*A billion investors*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/a-billion-investors-v42.0.pdf), 88 pages: many investors do not make a price
    right, because what they get wrong together stays in it.
  - [*Hard to beat and still wrong*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/hard-to-beat-and-still-wrong-v42.0.pdf), 57 pages: a model in which each
    trader knows a part; each is nearly level with the price, and the price is far from what they know together.
  - [*When correction stops*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/when-correction-stops-v42.0.pdf), 84 pages: how the pay for putting prices
    right can fail, for errors that the public cannot see.
  - [*What helps*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/what-helps-v42.0.pdf), 37 pages: who pays whom for bringing a wrong price back, and
    remedies that work against themselves.
  - [*Who wins, and what can be seen from outside*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/who-wins-v42.0.pdf), 47 pages: limits on gains, and what
    prices and orders can and cannot show about the error.
  - [*When the terms change*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/when-the-terms-change-v42.0.pdf), 75 pages: what is left of a price's error when those who correct it pay for their means on other terms than a rent committed in advance.
  - [*The record*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/the-record-v42.0.pdf), 62 pages: cases with numbers and sources, open questions, and
    ideas that were found false, empty or already known.

Second AI readers have read the companion works and the record in parts; not every statement in them has had a second
reading, and they have no claims register. No human referee has examined them.

No formula in the text foretells how large an error will be. We tried one, and it failed. The proofs were written and checked by AI systems under the direction of the author, who is responsible for
the text. In the text of 71 pages and its appendices, each was checked by a reader other than its own author except one short proof, which is marked; a few steps also with the proof checker Lean.
No human referee has examined them. Where the text says that something was not found in print, it means: not found
in the works that we could read.

Corrected in the book and in its Part 4 (Section 4.15): at a = 0.15 the computations do not determine the sign
of the gap between the threshold rules and F_c(k/3); the introduction of the section and `claims_v410.json` said
that the gap is negative there. No result number or page number changes.

Corrected in the new results (the paragraph after the proposition on short foresight): the revenue of at least
1.5 c_0 for news in equal steps, known one period ahead, holds at every error of at least 1.875 times the variance
of one step. The old sentence named no error, and for errors below a tenth of a step it is false.

Corrected in the book, its Part 1, the core text and the new results (capacity rented in advance). The floor of twice the rent
on the pricing error holds when one amount of capacity is rented for all time. It is not enough that the amounts are
fixed in advance: with a public timetable of capacity, fixed beforehand, the floor is gone (Theorem 4.29 of the book).
Two sentences of the core text and three statements of the new results were false as worded; other places now say the
same condition in full. No theorem of the book changes.

Corrected in the new results (two statements on noise of random size). Proposition N28.1(iv) asked that the size of
the noise be independent of the outcome, of the noise increments and of the private records. That is not enough: with a
public random draw the size can follow the price, and the gain can reach 0.5 S against the stated 0.399 S. The size must
also be independent of all public signals other than the order flow and the size itself. Proposition N32.5(iv) had a
related gap and now asks that the public record hold only the flow and the noise size. The cases of a noise size fixed in
advance or capped are unchanged. `claims_v412.json` carries the same corrected statements.

Corrected in the new results (information through links): two published statements that were false as worded.
First, the formula for the links. The theorem and its table of cases asked separately that the coins of the observers
and the public starting record be independent of the noises, and that the noises be independent of the signal and of the
coins. Read one by one, these conditions allow the value to be told to the public at an effort as small as one likes. They
must hold for coins, starting record, signal and noises taken together. Second, the corollary of the theorem: it fails
when somebody who sees the same data without trading stands on the public's side, and it now excludes that. The bound of
the theorem stands, and so do the two uses of the corollary in the table. A third line of that table, on bills for research and capacity, named the corollary
as a ground it does not use; the line now says what those results rest on. No theorem on bills or discovery changes.

Also now worded "taken together" (new results, and the reference page that the book and every part print): where a coin,
another public signal, a noise size or the noise was said to be independent of several things.

arXiv ([arXiv:2612.40434](https://arxiv.org/abs/2612.40434), v1, 24 December 2026) holds Edition v40.1, 769 pages.
Later editions, and this one, are on GitHub and Zenodo, not on arXiv.
Known errors of that version are named in `CHANGELOG.md`.

Also repaired: a `make filters` target that builds the compiled
filters of the check programs; `analyse_balance.py` runs without an argument; four missing rows added to the saved
output `verify_law4_reg.out`.

Also repaired: `make verify-cert525-full` stopped at once on macOS when the path of `PYTHON` was long; it now calls
`verification/generators/cert5_25/run_tile.sh` for each tile. The check of Certificate 8.23 (run by `make verify-certs`)
printed `NOT_CERTIFIED_AS_SHIPPED` for the amplitude band [0.8e-11, 1.2e-11] without saying that nothing is claimed
there. The book says it: the certificate holds on [1.5e-13, 2.5e-13] only. The printed lines now say so. No claim and no
number changes.

Apart from these, unchanged: the book, its parts, the core text of 90 pages and the 219 pages of new results.

| Asset | Pages | Bytes | SHA-256 |
|---|---:|---:|---|
| `how-wrong-can-a-price-be-v42.0.pdf` | 71 | 719,500 | `4a6a738162630500b6e0fa1a3173a749cb3a4e01e59ca947486dc1ad2952b62d` |
| `how-wrong-can-a-price-be-v42.0-appendices.pdf` | 43 | 612,705 | `97797694f9e5616552997f02defdcbf86d907c0b25475c6ed76723ed6cafc83a` |
| `a-billion-investors-v42.0.pdf` | 88 | 915,608 | `9e8740d10afc1647d433ca2ffd8369da50b1f511dac7112222a567be18e21081` |
| `hard-to-beat-and-still-wrong-v42.0.pdf` | 57 | 711,012 | `7968762ed93e4380d405800e633e64ebefe2ff11a7fab324355eb23cb7d78d1f` |
| `when-correction-stops-v42.0.pdf` | 84 | 900,978 | `5f605521593e61af0ccf39189326a7f5159c15617e1877466ce7817cfef26ba2` |
| `what-helps-v42.0.pdf` | 37 | 541,609 | `ddc70922ad5c04bde154643bf75e0391f2d763f7b9dd29853b0f286bbef1c548` |
| `who-wins-v42.0.pdf` | 47 | 637,409 | `e4743266c5823b6ca49d48372ee01983cd9386bd63a0a8f514e8a3dc0ffd36a9` |
| `when-the-terms-change-v42.0.pdf` | 75 | 826,319 | `aa16d4f687a720a0ddf62bbccbc895cc8ffbb2c23be19b96998702c8d7b7b7e6` |
| `the-record-v42.0.pdf` | 62 | 573,298 | `1b040ffed74331e8b89ab4c4820552ab97e11bdc3f438edfffc3904ef19fc4fd` |
| `the-price-of-being-right-v41.0.pdf` | 1317 | 7,886,755 | `bff09357efbf2655b3d307a39d36dd6ff595ea2ea3083a5463b19088f1d2ccc1` |
| `the-price-of-being-right-v41.2-core-text.pdf` | 90 | 884,085 | `9979876d20329b9a32594353ed8fd8167864c86f9b99dfaafec9d2ca6d1d462c` |
| `the-price-of-being-right-v41.2-new-results.pdf` | 219 | 1,741,516 | `49f06f25cd42a7b4b82dbda0a6cacd97fc13b76b79da956f1d2aa57d6e3bb031` |
| `the-price-of-being-right-v41.0-part1.pdf` | 220 | 1,753,923 | `98b5162d0db13f9ccc9b2a4ecb0fd3b0a00eb59fc4879cd51bf296d901d41282` |
| `the-price-of-being-right-v41.0-part2.pdf` | 258 | 2,038,207 | `fc5357846f328f2e14ac1fed94c81d784c9504779b56885449e8ce379bc6481a` |
| `the-price-of-being-right-v41.0-part3.pdf` | 125 | 1,235,152 | `8fef770bcbb1dbc18063b9ea8ec326a3c8f0b1231c884211a5618d32bc85d2f5` |
| `the-price-of-being-right-v41.0-part4.pdf` | 166 | 1,469,050 | `4e7d7da1cf6a70eaaed516f130979f0499030b9218f74065aede6be505deb586` |
| `the-price-of-being-right-v41.0-part5.pdf` | 259 | 1,959,271 | `b92be842f44167274d6319933b0a00d3d2f34bbe2ba7420a27f757a8e97a9df1` |
| `the-price-of-being-right-v41.0-part6.pdf` | 77 | 856,527 | `bd782141611dfc491c7089909afd343382cd1beb70e039736f402787728e166c` |
| `the-price-of-being-right-v41.0-part7.pdf` | 31 | 552,107 | `6cccbb57c45b70e1959db0a8ccdbf29fbfdd150a29af5c35ec41de12c056bcd3` |
| `the-price-of-being-right-v41.0-part8.pdf` | 125 | 1,239,099 | `866e02e84d7e2181d43e8419b2eeb30f04c5eba5b75b82420b0bf9d112d0bc4d` |
| `the-price-of-being-right-v41.0-part9.pdf` | 56 | 733,016 | `7b8323bae56d3d6650713b958a4058b345991cada57b4d95f5ae0c6d94b03c31` |

Rebuilt, under the same names, with the corrections above: `the-price-of-being-right-v41.0.pdf`, `the-price-of-being-right-v41.2-core-text.pdf`, `the-price-of-being-right-v41.2-new-results.pdf`, `the-price-of-being-right-v41.0-part1.pdf`, `the-price-of-being-right-v41.0-part2.pdf`, `the-price-of-being-right-v41.0-part3.pdf`, `the-price-of-being-right-v41.0-part4.pdf`, `the-price-of-being-right-v41.0-part5.pdf`, `the-price-of-being-right-v41.0-part6.pdf`, `the-price-of-being-right-v41.0-part7.pdf`, `the-price-of-being-right-v41.0-part8.pdf`, `the-price-of-being-right-v41.0-part9.pdf`.


Register of the new text: `how-wrong/claims.json` (276 entries). Zenodo archives a release after its publication and
then assigns its version DOI. The DOI of v41.2 is `10.5281/zenodo.25614494`; the concept DOI `10.5281/zenodo.25565264`
resolves to the latest archived edition.
