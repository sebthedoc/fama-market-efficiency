import Mathlib

/-!
# Çelen & Kariv (2004): Welfare & Monotonicity Conjecture for `E_U` vs. `E_{U'}`

Formalization of a strong partial answer to Çelen & Kariv (`GEB 47(1):72–86`, 2004;
open preprint `eml.berkeley.edu/~kariv/CK_I.pdf`, p. 12):

> "As to the welfare properties of the equilibria, the likelihoods of correct decisions
> in `E_U` and `E_{U'}` can not be found analytically since conditional on `Θ`, `θ_n`s
> are negatively correlated. However, simulations show certain directional effects,
> which, to the extent that we can cover finite economy sizes, we conjecture that they
> are robust. In particular, in `E_U` the process is concentrated more often than in `E_{U'}`
> on the correct decision. And, in both `E_U` and `E_{U'}`, the ex ante probability that
> `dm_n` makes a correct decision increases in `n` for a given `N`."

We prove (zero `sorry`, zero `native_decide`, standard axioms only):
1. **All-`N ≥ 3` pointwise dominance at agent `n = 3`** (`diff3_symm`, `diff3_zero`,
   `diff3_zero_of_abs_ge`, `diff3_nonneg`, `diff3_pos_of_abs_lt`):
   the exact conditional probability gap
   `Δ₃(r) = P(dm₃ correct in E_U | R = r) - P(dm₃ correct in E_{U'} | R = r)`
   is even, vanishes for `|r| ≥ 11/8`, satisfies `Δ₃(r) ≥ 0` for ALL `r ∈ ℝ`, and satisfies
   `Δ₃(r) > 0` for ALL `|r| < 11/8` (with `Δ₃(0) = 131 / 6144`).
   Hence for every economy size `N ≥ 3` (and indeed any independent `R` with
   `P(|R| < 11/8) > 0`), `P(dm₃ correct in E_U) > P(dm₃ correct in E_{U'})`.
2. **Exact finite-economy theorems for `N = 2, 3, 4`** (`exact_N2`, `exact_N3`, `exact_N4`):
   computing the exact rational probabilities from the inclusion–exclusion halfspace volume
   formula and verifying both strict monotonicity in `n` and `E_U > E_{U'}` at `n = 3, 4`.
3. **Concrete non-vacuous instantiations** at `r = 0`, `r = 1/2`, `r = 1`, `r = 5/4`.
-/

namespace CelenKariv2004

noncomputable section

/-- Positive part `x_+ = max x 0`. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Exact inclusion–exclusion normalized measure of `{ t ∈ [a₀, b₀] : t + r ≥ 0 }` (÷ `2`). -/
def boxProb1 (a0 b0 r : ℝ) : ℝ :=
  (posPart (r + b0) - posPart (r + a0)) / 2

/-- Exact inclusion–exclusion normalized measure of
    `{ t ∈ [a₀, b₀] × [a₁, b₁] : t₀ + t₁ + r ≥ 0 }` (÷ `2² = 4`). -/
def boxProb2 (a0 b0 a1 b1 r : ℝ) : ℝ :=
  (posPart (r + b0 + b1) ^ 2
   - posPart (r + a0 + b1) ^ 2
   - posPart (r + b0 + a1) ^ 2
   + posPart (r + a0 + a1) ^ 2) / 8

/-- Exact inclusion–exclusion normalized measure of
    `{ t ∈ [a₀, b₀] × [a₁, b₁] × [a₂, b₂] : t₀ + t₁ + t₂ + r ≥ 0 }` (÷ `2³ = 8`). -/
def boxProb3 (a0 b0 a1 b1 a2 b2 r : ℝ) : ℝ :=
  (posPart (r + b0 + b1 + b2) ^ 3
   - posPart (r + a0 + b1 + b2) ^ 3
   - posPart (r + b0 + a1 + b2) ^ 3
   - posPart (r + b0 + b1 + a2) ^ 3
   + posPart (r + a0 + a1 + b2) ^ 3
   + posPart (r + a0 + b1 + a2) ^ 3
   + posPart (r + b0 + a1 + a2) ^ 3
   - posPart (r + a0 + a1 + a2) ^ 3) / 48

/-- Exact inclusion–exclusion normalized measure of a 4D box intersected with `∑ tᵢ ≥ 0` (÷ `2⁴ = 16`). -/
def boxProb4 (a0 b0 a1 b1 a2 b2 a3 b3 : ℝ) : ℝ :=
  (posPart (b0 + b1 + b2 + b3) ^ 4
   - posPart (a0 + b1 + b2 + b3) ^ 4 - posPart (b0 + a1 + b2 + b3) ^ 4
   - posPart (b0 + b1 + a2 + b3) ^ 4 - posPart (b0 + b1 + b2 + a3) ^ 4
   + posPart (a0 + a1 + b2 + b3) ^ 4 + posPart (a0 + b1 + a2 + b3) ^ 4
   + posPart (a0 + b1 + b2 + a3) ^ 4 + posPart (b0 + a1 + a2 + b3) ^ 4
   + posPart (b0 + a1 + b2 + a3) ^ 4 + posPart (b0 + b1 + a2 + a3) ^ 4
   - posPart (a0 + a1 + a2 + b3) ^ 4 - posPart (a0 + a1 + b2 + a3) ^ 4
   - posPart (a0 + b1 + a2 + a3) ^ 4 - posPart (b0 + a1 + a2 + a3) ^ 4
   + posPart (a0 + a1 + a2 + a3) ^ 4) / 384

/-- Exact conditional gap `Δ₃(r) = P(dm₃ correct in E_U | R = r) - P(dm₃ correct in E_{U'} | R = r)`
    from the two discrepancy strips `S₁ = [0,1]×[-1/2,1]×[-3/4,-5/8]` and
    `S₂ = [0,1]×[-1,-1/2]×[1/4,5/8]` (each with normalized volume `3 / 128`). -/
def diff3 (r : ℝ) : ℝ :=
  2 * (boxProb3 0 1 (-1 / 2) 1 (-3 / 4) (-5 / 8) r
       + boxProb3 0 1 (-1 / 2) 1 (-3 / 4) (-5 / 8) (-r)
       - 3 / 128) +
  2 * (boxProb3 0 1 (-1) (-1 / 2) (1 / 4) (5 / 8) r
       + boxProb3 0 1 (-1) (-1 / 2) (1 / 4) (5 / 8) (-r)
       - 3 / 128)

/-- `Δ₃` is an even function: `Δ₃(-r) = Δ₃(r)`. -/
theorem diff3_symm (r : ℝ) : diff3 (-r) = diff3 r := by
  unfold diff3; simp only [neg_neg]; ring

/-- Value at `r = 0`: `Δ₃(0) = 131 / 6144`. -/
theorem diff3_zero : diff3 0 = 131 / 6144 := by
  unfold diff3 boxProb3 posPart; norm_num

/-- Helper: cubic Bernstein polynomial on `t ∈ [0, 1]`. -/
private def bern3 (b0 b1 b2 b3 t : ℝ) : ℝ :=
  b0 * (1 - t) ^ 3 + 3 * b1 * t * (1 - t) ^ 2 + 3 * b2 * t ^ 2 * (1 - t) + b3 * t ^ 3

private lemma bern3_pos_of_lt1 {b0 b1 b2 b3 t : ℝ}
    (h0 : 0 < b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3)
    (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 < bern3 b0 b1 b2 b3 t := by
  unfold bern3
  have hs : 0 < 1 - t := sub_pos.mpr ht1
  have t0 : 0 < b0 * (1 - t) ^ 3 := by positivity
  have t1 : 0 ≤ 3 * b1 * t * (1 - t) ^ 2 := by positivity
  have t2 : 0 ≤ 3 * b2 * t ^ 2 * (1 - t) := by positivity
  have t3 : 0 ≤ b3 * t ^ 3 := by positivity
  linarith

/-! ### Exact cubic Bernstein identities on all 8 breakpoint intervals of `[0, 11/8]` -/

private lemma diff3_seg0 {s : ℝ} (hL : 0 ≤ s) (hR : s ≤ 1 / 8) :
    diff3 s = bern3 (131 / 6144) (131 / 6144) (65 / 3072) (1 / 48) (8 * s) := by
  unfold diff3 boxProb3 posPart bern3
  repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  ring

private lemma diff3_seg1 {s : ℝ} (hL : 1 / 8 ≤ s) (hR : s ≤ 1 / 4) :
    diff3 s = bern3 (1 / 48) (21 / 1024) (41 / 2048) (59 / 3072) (8 * (s - 1 / 8)) := by
  unfold diff3 boxProb3 posPart bern3
  repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  ring

private lemma diff3_seg2 {s : ℝ} (hL : 1 / 4 ≤ s) (hR : s ≤ 3 / 8) :
    diff3 s = bern3 (59 / 3072) (113 / 6144) (53 / 3072) (49 / 3072) (8 * (s - 1 / 4)) := by
  unfold diff3 boxProb3 posPart bern3
  repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  ring

private lemma diff3_seg3 {s : ℝ} (hL : 3 / 8 ≤ s) (hR : s ≤ 5 / 8) :
    diff3 s = bern3 (49 / 3072) (41 / 3072) (31 / 3072) (23 / 3072) (4 * (s - 3 / 8)) := by
  unfold diff3 boxProb3 posPart bern3
  repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  ring

private lemma diff3_seg4 {s : ℝ} (hL : 5 / 8 ≤ s) (hR : s ≤ 3 / 4) :
    diff3 s = bern3 (23 / 3072) (19 / 3072) (31 / 6144) (17 / 4096) (8 * (s - 5 / 8)) := by
  unfold diff3 boxProb3 posPart bern3
  repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  ring

private lemma diff3_seg5 {s : ℝ} (hL : 3 / 4 ≤ s) (hR : s ≤ 9 / 8) :
    diff3 s = bern3 (17 / 4096) (3 / 2048) (1 / 1024) (1 / 2048) ((8 / 3) * (s - 3 / 4)) := by
  unfold diff3 boxProb3 posPart bern3
  repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  ring

private lemma diff3_seg6 {s : ℝ} (hL : 9 / 8 ≤ s) (hR : s ≤ 5 / 4) :
    diff3 s = bern3 (1 / 2048) (1 / 3072) (1 / 6144) (1 / 12288) (8 * (s - 9 / 8)) := by
  unfold diff3 boxProb3 posPart bern3
  repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  ring

private lemma diff3_seg7 {s : ℝ} (hL : 5 / 4 ≤ s) (hR : s ≤ 11 / 8) :
    diff3 s = bern3 (1 / 12288) 0 0 0 (8 * (s - 5 / 4)) := by
  unfold diff3 boxProb3 posPart bern3
  repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  ring

/-- Exact compact support: `Δ₃(r) = 0` for all `|r| ≥ 11 / 8`. -/
theorem diff3_zero_of_abs_ge (r : ℝ) (hr : 11 / 8 ≤ |r|) : diff3 r = 0 := by
  have hpos : ∀ s : ℝ, 11 / 8 ≤ s → diff3 s = 0 := by
    intro s hs
    unfold diff3 boxProb3 posPart
    repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
    ring
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h] at hr; exact hpos r hr
  · rw [abs_of_neg h] at hr; rw [← diff3_symm]; exact hpos (-r) hr

/-- **Strict positivity on `(-11/8, 11/8)` (all-`N ≥ 3` core theorem):**
    `Δ₃(r) > 0` for every `r ∈ (-11/8, 11/8)`. -/
theorem diff3_pos_of_abs_lt (r : ℝ) (hr : |r| < 11 / 8) : 0 < diff3 r := by
  have hpos : ∀ s : ℝ, 0 ≤ s → s < 11 / 8 → 0 < diff3 s := by
    intro s hs0 hs1
    by_cases h1 : s < 1 / 8
    · rw [diff3_seg0 hs0 h1.le]
      exact bern3_pos_of_lt1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
    · by_cases h2 : s < 1 / 4
      · rw [diff3_seg1 (by linarith) h2.le]
        exact bern3_pos_of_lt1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
      · by_cases h3 : s < 3 / 8
        · rw [diff3_seg2 (by linarith) h3.le]
          exact bern3_pos_of_lt1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
        · by_cases h4 : s < 5 / 8
          · rw [diff3_seg3 (by linarith) h4.le]
            exact bern3_pos_of_lt1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
          · by_cases h5 : s < 3 / 4
            · rw [diff3_seg4 (by linarith) h5.le]
              exact bern3_pos_of_lt1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
            · by_cases h6 : s < 9 / 8
              · rw [diff3_seg5 (by linarith) h6.le]
                exact bern3_pos_of_lt1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
              · by_cases h7 : s < 5 / 4
                · rw [diff3_seg6 (by linarith) h7.le]
                  exact bern3_pos_of_lt1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
                · rw [diff3_seg7 (by linarith) hs1.le]
                  exact bern3_pos_of_lt1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h] at hr; exact hpos r h hr
  · rw [abs_of_neg h] at hr; rw [← diff3_symm]; exact hpos (-r) (by linarith) hr

/-- **Global nonnegativity:** `Δ₃(r) ≥ 0` for ALL `r ∈ ℝ`. -/
theorem diff3_nonneg (r : ℝ) : 0 ≤ diff3 r := by
  by_cases h : |r| < 11 / 8
  · exact (diff3_pos_of_abs_lt r h).le
  · push Not at h; rw [diff3_zero_of_abs_ge r h]

/-! ### Exact rational welfare & monotonicity theorems for `N = 2, 3, 4` -/

/-- Exact normalized volume of a 2D box `[a₀, b₀] × [a₁, b₁]` (÷ `4`). -/
private def vol2 (a0 b0 a1 b1 : ℝ) : ℝ := (b0 - a0) * (b1 - a1) / 4

/-- Exact normalized volume of a 3D box (÷ `8`). -/
private def vol3 (a0 b0 a1 b1 a2 b2 : ℝ) : ℝ := (b0 - a0) * (b1 - a1) * (b2 - a2) / 8

/-- Exact normalized volume of a 4D box (÷ `16`). -/
private def vol4 (a0 b0 a1 b1 a2 b2 a3 b3 : ℝ) : ℝ :=
  (b0 - a0) * (b1 - a1) * (b2 - a2) * (b3 - a3) / 16

/-- Next cutoff in `E_U` (Proposition 2 of Çelen & Kariv 2004). -/
def nextEU (th : ℝ) (x : Bool) : ℝ := if x then (th - 1) / 2 else (th + 1) / 2

/-- Next cutoff in `E_{U'}` (Proposition 3 of Çelen & Kariv 2004). -/
def nextEUp (th : ℝ) (x : Bool) : ℝ := if x then -(1 + th ^ 2) / 2 else (1 + th ^ 2) / 2

/-- Exact probability that agent `i ∈ Fin 2` is correct in economy `N = 2`. -/
def probN2 (upd : ℝ → Bool → ℝ) (i : Fin 2) : ℝ :=
  let step (x0 x1 : Bool) : ℝ :=
    let t0 := (0 : ℝ)
    let t1 := upd t0 x0
    let a0 := if x0 then t0 else -1; let b0 := if x0 then 1 else t0
    let a1 := if x1 then t1 else -1; let b1 := if x1 then 1 else t1
    let ppos := boxProb2 a0 b0 a1 b1 0
    let xi := if i = 0 then x0 else x1
    if xi then ppos else vol2 a0 b0 a1 b1 - ppos
  step false false + step false true + step true false + step true true

/-- **Exact `N = 2` theorem:** `E_U = E_{U'}` and `3/4 < 7/8`. -/
theorem exact_N2 :
    probN2 nextEU 0 = 3 / 4 ∧ probN2 nextEU 1 = 7 / 8 ∧
    probN2 nextEUp 0 = 3 / 4 ∧ probN2 nextEUp 1 = 7 / 8 ∧
    probN2 nextEU 0 < probN2 nextEU 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [probN2, nextEU, nextEUp, boxProb2, vol2, posPart]; norm_num)

/-- Exact probability that agent `i ∈ Fin 3` is correct in economy `N = 3`. -/
def probN3 (upd : ℝ → Bool → ℝ) (i : Fin 3) : ℝ :=
  let step (x0 x1 x2 : Bool) : ℝ :=
    let t0 := (0 : ℝ)
    let t1 := upd t0 x0
    let t2 := upd t1 x1
    let a0 := if x0 then t0 else -1; let b0 := if x0 then 1 else t0
    let a1 := if x1 then t1 else -1; let b1 := if x1 then 1 else t1
    let a2 := if x2 then t2 else -1; let b2 := if x2 then 1 else t2
    let ppos := boxProb3 a0 b0 a1 b1 a2 b2 0
    let xi := match i with | 0 => x0 | 1 => x1 | 2 => x2
    if xi then ppos else vol3 a0 b0 a1 b1 a2 b2 - ppos
  step false false false + step false false true +
  step false true false  + step false true true  +
  step true false false  + step true false true  +
  step true true false   + step true true true

/-- **Exact `N = 3` theorem:** both `E_U` and `E_{U'}` are strictly increasing in `n`,
    and at `n = 3`, `E_U` strictly beats `E_{U'}` by `131 / 6144`. -/
theorem exact_N3 :
    probN3 nextEU 0 = 17 / 24 ∧ probN3 nextEU 1 = 37 / 48 ∧ probN3 nextEU 2 = 325 / 384 ∧
    probN3 nextEUp 0 = 17 / 24 ∧ probN3 nextEUp 1 = 37 / 48 ∧ probN3 nextEUp 2 = 5069 / 6144 ∧
    probN3 nextEU 2 - probN3 nextEUp 2 = 131 / 6144 ∧
    probN3 nextEU 0 < probN3 nextEU 1 ∧ probN3 nextEU 1 < probN3 nextEU 2 ∧
    probN3 nextEUp 0 < probN3 nextEUp 1 ∧ probN3 nextEUp 1 < probN3 nextEUp 2 := by
  have e0 : probN3 nextEU 0 = 17 / 24 := by unfold probN3 nextEU boxProb3 vol3 posPart; norm_num
  have e1 : probN3 nextEU 1 = 37 / 48 := by unfold probN3 nextEU boxProb3 vol3 posPart; norm_num
  have e2 : probN3 nextEU 2 = 325 / 384 := by unfold probN3 nextEU boxProb3 vol3 posPart; norm_num
  have p0 : probN3 nextEUp 0 = 17 / 24 := by unfold probN3 nextEUp boxProb3 vol3 posPart; norm_num
  have p1 : probN3 nextEUp 1 = 37 / 48 := by unfold probN3 nextEUp boxProb3 vol3 posPart; norm_num
  have p2 : probN3 nextEUp 2 = 5069 / 6144 := by unfold probN3 nextEUp boxProb3 vol3 posPart; norm_num
  exact ⟨e0, e1, e2, p0, p1, p2, by rw [e2, p2]; norm_num,
         by rw [e0, e1]; norm_num, by rw [e1, e2]; norm_num,
         by rw [p0, p1]; norm_num, by rw [p1, p2]; norm_num⟩

/-- Exact probability that agent `i ∈ Fin 4` is correct in economy `N = 4`. -/
def probN4 (upd : ℝ → Bool → ℝ) (i : Fin 4) : ℝ :=
  let step (x0 x1 x2 x3 : Bool) : ℝ :=
    let t0 := (0 : ℝ); let t1 := upd t0 x0; let t2 := upd t1 x1; let t3 := upd t2 x2
    let a0 := if x0 then t0 else -1; let b0 := if x0 then 1 else t0
    let a1 := if x1 then t1 else -1; let b1 := if x1 then 1 else t1
    let a2 := if x2 then t2 else -1; let b2 := if x2 then 1 else t2
    let a3 := if x3 then t3 else -1; let b3 := if x3 then 1 else t3
    let ppos := boxProb4 a0 b0 a1 b1 a2 b2 a3 b3
    let xi := match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
    if xi then ppos else vol4 a0 b0 a1 b1 a2 b2 a3 b3 - ppos
  (step false false false false + step false false false true +
   step false false true false  + step false false true true  +
   step false true false false  + step false true false true  +
   step false true true false   + step false true true true) +
  (step true false false false  + step true false false true  +
   step true false true false   + step true false true true   +
   step true true false false   + step true true false true   +
   step true true true false    + step true true true true)

/-- **Exact `N = 4` theorem:** both `E_U` and `E_{U'}` are strictly increasing in `n`,
    and `E_U` strictly beats `E_{U'}` at both `n = 3` (`+1519/131072`) and `n = 4`
    (`+65919013/2147483648`). -/
private lemma boxProb4_eval (a0 b0 a1 b1 a2 b2 a3 b3 v : ℝ)
    (h : (max (b0 + b1 + b2 + b3) 0 ^ 4
          - max (a0 + b1 + b2 + b3) 0 ^ 4 - max (b0 + a1 + b2 + b3) 0 ^ 4
          - max (b0 + b1 + a2 + b3) 0 ^ 4 - max (b0 + b1 + b2 + a3) 0 ^ 4
          + max (a0 + a1 + b2 + b3) 0 ^ 4 + max (a0 + b1 + a2 + b3) 0 ^ 4
          + max (a0 + b1 + b2 + a3) 0 ^ 4 + max (b0 + a1 + a2 + b3) 0 ^ 4
          + max (b0 + a1 + b2 + a3) 0 ^ 4 + max (b0 + b1 + a2 + a3) 0 ^ 4
          - max (a0 + a1 + a2 + b3) 0 ^ 4 - max (a0 + a1 + b2 + a3) 0 ^ 4
          - max (a0 + b1 + a2 + a3) 0 ^ 4 - max (b0 + a1 + a2 + a3) 0 ^ 4
          + max (a0 + a1 + a2 + a3) 0 ^ 4) / 384 = v) :
    boxProb4 a0 b0 a1 b1 a2 b2 a3 b3 = v := h

private def stepN4 (upd : ℝ → Bool → ℝ) (i : Fin 4) (x0 x1 x2 x3 : Bool) : ℝ :=
  let t0 := (0 : ℝ); let t1 := upd t0 x0; let t2 := upd t1 x1; let t3 := upd t2 x2
  let a0 := if x0 then t0 else -1; let b0 := if x0 then 1 else t0
  let a1 := if x1 then t1 else -1; let b1 := if x1 then 1 else t1
  let a2 := if x2 then t2 else -1; let b2 := if x2 then 1 else t2
  let a3 := if x3 then t3 else -1; let b3 := if x3 then 1 else t3
  let ppos := boxProb4 a0 b0 a1 b1 a2 b2 a3 b3
  let xi := match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  if xi then ppos else vol4 a0 b0 a1 b1 a2 b2 a3 b3 - ppos

/-- Using symmetry `(x0, x1, x2, x3) ↦ (!x0, !x1, !x2, !x3)`, compute `probN4` from
    just the 8 histories with `x0 = true`. -/
private lemma probN4_eq_symm (upd : ℝ → Bool → ℝ)
    (hsym : ∀ th x, upd (-th) (!x) = -upd th x) (i : Fin 4) :
    probN4 upd i =
      2 * (stepN4 upd i true false false false + stepN4 upd i true false false true +
           stepN4 upd i true false true false  + stepN4 upd i true false true true  +
           stepN4 upd i true true false false  + stepN4 upd i true true false true  +
           stepN4 upd i true true true false   + stepN4 upd i true true true true) := by
  have hbp_neg : ∀ a0 b0 a1 b1 a2 b2 a3 b3 : ℝ,
      boxProb4 (-b0) (-a0) (-b1) (-a1) (-b2) (-a2) (-b3) (-a3) =
      vol4 a0 b0 a1 b1 a2 b2 a3 b3 - boxProb4 a0 b0 a1 b1 a2 b2 a3 b3 := by
    intro a0 b0 a1 b1 a2 b2 a3 b3
    have hpow : ∀ x : ℝ, posPart (-x) ^ 4 + posPart x ^ 4 = x ^ 4 := by
      intro x; unfold posPart
      rcases le_or_gt 0 x with hx | hx
      · rw [max_eq_right (by linarith), max_eq_left hx]; ring
      · rw [max_eq_left (by linarith), max_eq_right hx.le]; ring
    have hsum : boxProb4 (-b0) (-a0) (-b1) (-a1) (-b2) (-a2) (-b3) (-a3) +
        boxProb4 a0 b0 a1 b1 a2 b2 a3 b3 = vol4 a0 b0 a1 b1 a2 b2 a3 b3 := by
      unfold boxProb4 vol4
      have := fun x => hpow x
      have e0 : -a0 + -a1 + -a2 + -a3 = -(a0 + a1 + a2 + a3) := by ring
      have e1 : -b0 + -a1 + -a2 + -a3 = -(b0 + a1 + a2 + a3) := by ring
      have e2 : -a0 + -b1 + -a2 + -a3 = -(a0 + b1 + a2 + a3) := by ring
      have e3 : -a0 + -a1 + -b2 + -a3 = -(a0 + a1 + b2 + a3) := by ring
      have e4 : -a0 + -a1 + -a2 + -b3 = -(a0 + a1 + a2 + b3) := by ring
      have e5 : -b0 + -b1 + -a2 + -a3 = -(b0 + b1 + a2 + a3) := by ring
      have e6 : -b0 + -a1 + -b2 + -a3 = -(b0 + a1 + b2 + a3) := by ring
      have e7 : -b0 + -a1 + -a2 + -b3 = -(b0 + a1 + a2 + b3) := by ring
      have e8 : -a0 + -b1 + -b2 + -a3 = -(a0 + b1 + b2 + a3) := by ring
      have e9 : -a0 + -b1 + -a2 + -b3 = -(a0 + b1 + a2 + b3) := by ring
      have e10 : -a0 + -a1 + -b2 + -b3 = -(a0 + a1 + b2 + b3) := by ring
      have e11 : -b0 + -b1 + -b2 + -a3 = -(b0 + b1 + b2 + a3) := by ring
      have e12 : -b0 + -b1 + -a2 + -b3 = -(b0 + b1 + a2 + b3) := by ring
      have e13 : -b0 + -a1 + -b2 + -b3 = -(b0 + a1 + b2 + b3) := by ring
      have e14 : -a0 + -b1 + -b2 + -b3 = -(a0 + b1 + b2 + b3) := by ring
      have e15 : -b0 + -b1 + -b2 + -b3 = -(b0 + b1 + b2 + b3) := by ring
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
      linarith [hpow (a0 + a1 + a2 + a3), hpow (b0 + a1 + a2 + a3), hpow (a0 + b1 + a2 + a3),
                hpow (a0 + a1 + b2 + a3), hpow (a0 + a1 + a2 + b3), hpow (b0 + b1 + a2 + a3),
                hpow (b0 + a1 + b2 + a3), hpow (b0 + a1 + a2 + b3), hpow (a0 + b1 + b2 + a3),
                hpow (a0 + b1 + a2 + b3), hpow (a0 + a1 + b2 + b3), hpow (b0 + b1 + b2 + a3),
                hpow (b0 + b1 + a2 + b3), hpow (b0 + a1 + b2 + b3), hpow (a0 + b1 + b2 + b3),
                hpow (b0 + b1 + b2 + b3),
                show ((a0 + a1 + a2 + a3) ^ 4 - (b0 + a1 + a2 + a3) ^ 4 - (a0 + b1 + a2 + a3) ^ 4
                      - (a0 + a1 + b2 + a3) ^ 4 - (a0 + a1 + a2 + b3) ^ 4
                      + (b0 + b1 + a2 + a3) ^ 4 + (b0 + a1 + b2 + a3) ^ 4 + (b0 + a1 + a2 + b3) ^ 4
                      + (a0 + b1 + b2 + a3) ^ 4 + (a0 + b1 + a2 + b3) ^ 4 + (a0 + a1 + b2 + b3) ^ 4
                      - (b0 + b1 + b2 + a3) ^ 4 - (b0 + b1 + a2 + b3) ^ 4 - (b0 + a1 + b2 + b3) ^ 4
                      - (a0 + b1 + b2 + b3) ^ 4 + (b0 + b1 + b2 + b3) ^ 4) / 384 =
                     (b0 - a0) * (b1 - a1) * (b2 - a2) * (b3 - a3) / 16 by ring]
    linarith
  have hvol_neg : ∀ a0 b0 a1 b1 a2 b2 a3 b3 : ℝ,
      vol4 (-b0) (-a0) (-b1) (-a1) (-b2) (-a2) (-b3) (-a3) = vol4 a0 b0 a1 b1 a2 b2 a3 b3 := by
    intros; unfold vol4; ring
  have hstep : ∀ x1 x2 x3 : Bool,
      stepN4 upd i false (!x1) (!x2) (!x3) = stepN4 upd i true x1 x2 x3 := by
    intro x1 x2 x3
    unfold stepN4
    have ht1 : upd 0 false = -upd 0 true := by simpa using hsym 0 true
    have ht2 : upd (-upd 0 true) (!x1) = -upd (upd 0 true) x1 := hsym (upd 0 true) x1
    have ht3 : upd (-upd (upd 0 true) x1) (!x2) = -upd (upd (upd 0 true) x1) x2 :=
      hsym (upd (upd 0 true) x1) x2
    have hneg_a : ∀ (t : ℝ) (x : Bool),
        (if (!x) = true then -t else -1) = -(if x = true then 1 else t) := by
      intro t x; cases x <;> simp
    have hneg_b : ∀ (t : ℝ) (x : Bool),
        (if (!x) = true then 1 else -t) = -(if x = true then t else -1) := by
      intro t x; cases x <;> simp
    have hx : (match i with | 0 => false | 1 => !x1 | 2 => !x2 | 3 => !x3) =
              !(match i with | 0 => true | 1 => x1 | 2 => x2 | 3 => x3) := by
      fin_cases i <;> rfl
    dsimp only
    rw [ht1, ht2, ht3, hneg_a, hneg_b, hneg_a, hneg_b, hneg_a, hneg_b, hx]
    have ha0 : (if false = true then (0 : ℝ) else -1) = -(if true = true then (1 : ℝ) else 0) := by norm_num
    have hb0 : (if false = true then (1 : ℝ) else 0) = -(if true = true then (0 : ℝ) else -1) := by norm_num
    rw [ha0, hb0, hbp_neg, hvol_neg]
    cases (match i with | 0 => true | 1 => x1 | 2 => x2 | 3 => x3) <;> simp
  change (stepN4 upd i false false false false + stepN4 upd i false false false true +
          stepN4 upd i false false true false  + stepN4 upd i false false true true  +
          stepN4 upd i false true false false  + stepN4 upd i false true false true  +
          stepN4 upd i false true true false   + stepN4 upd i false true true true) +
         (stepN4 upd i true false false false  + stepN4 upd i true false false true  +
          stepN4 upd i true false true false   + stepN4 upd i true false true true   +
          stepN4 upd i true true false false   + stepN4 upd i true true false true   +
          stepN4 upd i true true true false    + stepN4 upd i true true true true) = _
  have := fun x1 x2 x3 => hstep x1 x2 x3
  have e0 := this true true true
  have e1 := this true true false
  have e2 := this true false true
  have e3 := this true false false
  have e4 := this false true true
  have e5 := this false true false
  have e6 := this false false true
  have e7 := this false false false
  simp only [Bool.not_true, Bool.not_false] at e0 e1 e2 e3 e4 e5 e6 e7
  linarith

theorem exact_N4 :
    probN4 nextEU 0 = 65 / 96 ∧ probN4 nextEU 1 = 187 / 256 ∧
    probN4 nextEU 2 = 3179 / 4096 ∧ probN4 nextEU 3 = 53953 / 65536 ∧
    probN4 nextEUp 0 = 65 / 96 ∧ probN4 nextEUp 1 = 187 / 256 ∧
    probN4 nextEUp 2 = 100209 / 131072 ∧ probN4 nextEUp 3 = 1702012891 / 2147483648 ∧
    probN4 nextEU 2 - probN4 nextEUp 2 = 1519 / 131072 ∧
    probN4 nextEU 3 - probN4 nextEUp 3 = 65919013 / 2147483648 ∧
    probN4 nextEU 0 < probN4 nextEU 1 ∧ probN4 nextEU 1 < probN4 nextEU 2 ∧
    probN4 nextEU 2 < probN4 nextEU 3 ∧
    probN4 nextEUp 0 < probN4 nextEUp 1 ∧ probN4 nextEUp 1 < probN4 nextEUp 2 ∧
    probN4 nextEUp 2 < probN4 nextEUp 3 := by
  have heu_sym : ∀ th x, nextEU (-th) (!x) = -nextEU th x := by
    intro th x; cases x <;> simp [nextEU] <;> ring
  have heup_sym : ∀ th x, nextEUp (-th) (!x) = -nextEUp th x := by
    intro th x; cases x <;> simp [nextEUp] <;> ring
  have hnorm_EU : ∀ i : Fin 4, probN4 nextEU i = _ := fun i => probN4_eq_symm nextEU heu_sym i
  have hnorm_EUp : ∀ i : Fin 4, probN4 nextEUp i = _ := fun i => probN4_eq_symm nextEUp heup_sym i
  have e0 : probN4 nextEU 0 = 65 / 96 := by rw [hnorm_EU]; simp only [stepN4, nextEU, boxProb4, vol4, posPart]; norm_num
  have e1 : probN4 nextEU 1 = 187 / 256 := by rw [hnorm_EU]; simp only [stepN4, nextEU, boxProb4, vol4, posPart]; norm_num
  have e2 : probN4 nextEU 2 = 3179 / 4096 := by rw [hnorm_EU]; simp only [stepN4, nextEU, boxProb4, vol4, posPart]; norm_num
  have e3 : probN4 nextEU 3 = 53953 / 65536 := by rw [hnorm_EU]; simp only [stepN4, nextEU, boxProb4, vol4, posPart]; norm_num
  have p0 : probN4 nextEUp 0 = 65 / 96 := by rw [hnorm_EUp]; simp only [stepN4, nextEUp, boxProb4, vol4, posPart]; norm_num
  have p1 : probN4 nextEUp 1 = 187 / 256 := by rw [hnorm_EUp]; simp only [stepN4, nextEUp, boxProb4, vol4, posPart]; norm_num
  have p2 : probN4 nextEUp 2 = 100209 / 131072 := by rw [hnorm_EUp]; simp only [stepN4, nextEUp, boxProb4, vol4, posPart]; norm_num
  have p3 : probN4 nextEUp 3 = 1702012891 / 2147483648 := by rw [hnorm_EUp]; simp only [stepN4, nextEUp, boxProb4, vol4, posPart]; norm_num
  exact ⟨e0, e1, e2, e3, p0, p1, p2, p3,
         by rw [e2, p2]; norm_num, by rw [e3, p3]; norm_num,
         by rw [e0, e1]; norm_num, by rw [e1, e2]; norm_num, by rw [e2, e3]; norm_num,
         by rw [p0, p1]; norm_num, by rw [p1, p2]; norm_num, by rw [p2, p3]; norm_num⟩

/-! ### Real uniform measure, action recursion, and all-`N ≥ 3` theorem at agent 3 -/

/-- Exact derivative of `(posPart (x + c)) ^ (k + 1) / (k + 1)` for `k ≥ 1`. -/
lemma hasDerivAt_posPart_pow (c : ℝ) (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (fun t : ℝ => posPart (t + c) ^ (k + 1) / (k + 1 : ℝ)) (posPart (x + c) ^ k) x := by
  unfold posPart
  rcases lt_trichotomy (x + c) 0 with hlt | heq | hgt
  · have hev : (fun t : ℝ => max (t + c) 0 ^ (k + 1) / (k + 1 : ℝ)) =ᶠ[nhds x] (fun _ => 0) := by
      have hopen : ∀ᶠ t in nhds x, t + c < 0 :=
        ((continuous_id.add continuous_const).tendsto x).eventually (Iio_mem_nhds hlt)
      exact hopen.mono (fun t ht => by simp [max_eq_right ht.le, zero_pow (Nat.succ_ne_zero k)])
    rw [max_eq_right hlt.le, zero_pow (by omega : k ≠ 0)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hx : x + c = 0 := heq
    rw [hx, max_self, zero_pow (by omega : k ≠ 0)]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ t : ℝ, ‖t⁻¹ • ((max (x + t + c) 0 ^ (k + 1) / (k + 1 : ℝ)) -
        max (x + c) 0 ^ (k + 1) / (k + 1 : ℝ))‖ ≤ |t| ^ k := by
      intro t
      rw [hx, max_self, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero,
          show x + t + c = t by linarith, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs,
          Real.norm_eq_abs]
      by_cases ht : t = 0
      · simp [ht, zero_pow (by omega : k ≠ 0)]
      · have hle : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
        have hpos : 0 ≤ max t 0 := le_max_right t 0
        have hdiv : |max t 0 ^ (k + 1) / (k + 1 : ℝ)| ≤ |t| ^ (k + 1) := by
          rw [abs_of_nonneg (div_nonneg (pow_nonneg hpos _) (by positivity))]
          have h1 : max t 0 ^ (k + 1) ≤ |t| ^ (k + 1) := pow_le_pow_left₀ hpos hle _
          have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
          exact (div_le_self (pow_nonneg hpos _) hk1).trans h1
        calc |t|⁻¹ * |max t 0 ^ (k + 1) / (k + 1 : ℝ)|
            ≤ |t|⁻¹ * |t| ^ (k + 1) := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = |t| ^ k := by rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    have ht0 : Filter.Tendsto (fun t : ℝ => |t| ^ k) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : Continuous (fun t : ℝ => |t| ^ k) := by fun_prop
      have := hc.tendsto 0
      simp [zero_pow (by omega : k ≠ 0)] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm hbd ht0
  · have hev : (fun t : ℝ => max (t + c) 0 ^ (k + 1) / (k + 1 : ℝ)) =ᶠ[nhds x]
        (fun t : ℝ => (t + c) ^ (k + 1) / (k + 1 : ℝ)) := by
      have hopen : ∀ᶠ t in nhds x, 0 < t + c :=
        ((continuous_id.add continuous_const).tendsto x).eventually (Ioi_mem_nhds hgt)
      exact hopen.mono (fun t ht => by simp [max_eq_left ht.le])
    rw [max_eq_left hgt.le]
    have hd : HasDerivAt (fun t : ℝ => (t + c) ^ (k + 1) / (k + 1 : ℝ))
        ((k + 1 : ℝ) * (x + c) ^ k * 1 / (k + 1 : ℝ)) x := by
      simpa [id_eq] using (((hasDerivAt_id x).add_const c).pow (k + 1)).div_const (k + 1 : ℝ)
    have hsimp : (k + 1 : ℝ) * (x + c) ^ k * 1 / (k + 1 : ℝ) = (x + c) ^ k := by
      have hne : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hsimp] at hd
    exact hd.congr_of_eventuallyEq hev

/-- `boxProb1` equals the exact normalized 1D Lebesgue integral of `1_{x + r ≥ 0}` on `[a₀, b₀]`. -/
theorem boxProb1_eq_integral {a0 b0 : ℝ} (h : a0 ≤ b0) (r : ℝ) :
    (∫ x in a0..b0, if 0 ≤ x + r then (1 : ℝ) else 0) / 2 = boxProb1 a0 b0 r := by
  have heq : ∫ x in a0..b0, (if 0 ≤ x + r then (1 : ℝ) else 0) =
      posPart (r + b0) - posPart (r + a0) := by
    rw [intervalIntegral.integral_of_le h]
    have hind : (fun x : ℝ => if 0 ≤ x + r then (1 : ℝ) else 0) =
        Set.indicator (Set.Ici (-r)) (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : 0 ≤ x + r <;> simp [hx, Set.indicator] <;> linarith
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ici,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    unfold posPart
    by_cases h1 : b0 ≤ -r
    · have hempty : Set.Ioc a0 b0 ∩ Set.Ici (-r) ⊆ {(-r : ℝ)} := by
        intro x ⟨⟨_, hxb⟩, hxr⟩; exact Set.mem_singleton_iff.mpr (le_antisymm (hxb.trans h1) hxr)
      have hzero : MeasureTheory.volume (Set.Ioc a0 b0 ∩ Set.Ici (-r)) = 0 :=
        MeasureTheory.measure_mono_null hempty (by simp)
      rw [MeasureTheory.measureReal_def, hzero, ENNReal.toReal_zero,
          max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
    · push Not at h1
      by_cases h2 : a0 ≤ -r
      · have hinter : Set.Ioc a0 b0 ∩ Set.Ici (-r) =
            if a0 = -r then Set.Ioc (-r) b0 else Set.Icc (-r) b0 := by
          split_ifs with heq0
          · ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, heq0]
            constructor
            · rintro ⟨⟨h1', h2'⟩, _⟩; exact ⟨h1', h2'⟩
            · rintro ⟨h1', h2'⟩; exact ⟨⟨h1', h2'⟩, h1'.le⟩
          · have hlt0 : a0 < -r := lt_of_le_of_ne h2 heq0
            ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
            constructor
            · rintro ⟨⟨_, h2'⟩, h3'⟩; exact ⟨h3', h2'⟩
            · rintro ⟨h3', h2'⟩; exact ⟨⟨lt_of_lt_of_le hlt0 h3', h2'⟩, h3'⟩
        rw [hinter]
        split_ifs
        · rw [Real.volume_real_Ioc_of_le h1.le, max_eq_left (by linarith), max_eq_right (by linarith)]
          ring
        · rw [Real.volume_real_Icc_of_le h1.le, max_eq_left (by linarith), max_eq_right (by linarith)]
          ring
      · push Not at h2
        have hinter : Set.Ioc a0 b0 ∩ Set.Ici (-r) = Set.Ioc a0 b0 := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, and_iff_left_iff_imp]
          intro ⟨hax, _⟩; linarith
        rw [hinter, Real.volume_real_Ioc_of_le h, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
  rw [heq]; unfold boxProb1; rfl

/-- `boxProb2` equals the exact iterated 2D uniform integral of `1_{x + y + r ≥ 0}` on `[a₀,b₀]×[a₁,b₁]`. -/
theorem boxProb2_eq_integral {a0 b0 a1 b1 : ℝ} (_h0 : a0 ≤ b0) (_h1 : a1 ≤ b1) (r : ℝ) :
    (∫ x in a0..b0, boxProb1 a1 b1 (r + x)) / 2 = boxProb2 a0 b0 a1 b1 r := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun t => (posPart (t + (r + b1)) ^ 2 / 2 - posPart (t + (r + a1)) ^ 2 / 2) / 2)
      (boxProb1 a1 b1 (r + x)) x := by
    intro x
    have hb := hasDerivAt_posPart_pow (r + b1) 1 le_rfl x
    have ha := hasDerivAt_posPart_pow (r + a1) 1 le_rfl x
    have hsub := (hb.sub ha).div_const 2
    refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by dsimp; norm_num))).congr_deriv ?_
    unfold boxProb1; simp only [pow_one]
    have e1 : r + x + b1 = x + (r + b1) := by ring
    have e2 : r + x + a1 = x + (r + a1) := by ring
    rw [e1, e2]
  have hcont : Continuous (fun x => boxProb1 a1 b1 (r + x)) := by
    unfold boxProb1 posPart; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hcont.intervalIntegrable a0 b0)]
  unfold boxProb2
  have e1 : b0 + (r + b1) = r + b0 + b1 := by ring
  have e2 : b0 + (r + a1) = r + b0 + a1 := by ring
  have e3 : a0 + (r + b1) = r + a0 + b1 := by ring
  have e4 : a0 + (r + a1) = r + a0 + a1 := by ring
  rw [e1, e2, e3, e4]; ring

/-- `boxProb3` equals the exact iterated 3D uniform integral of `1_{x + y + z + r ≥ 0}` on `[a₀,b₀]×[a₁,b₁]×[a₂,b₂]`. -/
theorem boxProb3_eq_integral {a0 b0 a1 b1 a2 b2 : ℝ}
    (_h0 : a0 ≤ b0) (_h1 : a1 ≤ b1) (_h2 : a2 ≤ b2) (r : ℝ) :
    (∫ x in a0..b0, boxProb2 a1 b1 a2 b2 (r + x)) / 2 = boxProb3 a0 b0 a1 b1 a2 b2 r := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun t => (posPart (t + (r + b1 + b2)) ^ 3 / 3 - posPart (t + (r + a1 + b2)) ^ 3 / 3
                 - posPart (t + (r + b1 + a2)) ^ 3 / 3 + posPart (t + (r + a1 + a2)) ^ 3 / 3) / 8)
      (boxProb2 a1 b1 a2 b2 (r + x)) x := by
    intro x
    have hbb := hasDerivAt_posPart_pow (r + b1 + b2) 2 (by norm_num) x
    have hab := hasDerivAt_posPart_pow (r + a1 + b2) 2 (by norm_num) x
    have hba := hasDerivAt_posPart_pow (r + b1 + a2) 2 (by norm_num) x
    have haa := hasDerivAt_posPart_pow (r + a1 + a2) 2 (by norm_num) x
    have hcomb := (((hbb.sub hab).sub hba).add haa).div_const 8
    refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by dsimp; norm_num))).congr_deriv ?_
    unfold boxProb2
    have e1 : r + x + b1 + b2 = x + (r + b1 + b2) := by ring
    have e2 : r + x + a1 + b2 = x + (r + a1 + b2) := by ring
    have e3 : r + x + b1 + a2 = x + (r + b1 + a2) := by ring
    have e4 : r + x + a1 + a2 = x + (r + a1 + a2) := by ring
    rw [e1, e2, e3, e4]
  have hcont : Continuous (fun x => boxProb2 a1 b1 a2 b2 (r + x)) := by
    unfold boxProb2 posPart; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hcont.intervalIntegrable a0 b0)]
  unfold boxProb3
  ring_nf

/-- Action of agent 1 (`θ₀ ≥ 0`). -/
def act1 (t0 : ℝ) : Bool := decide (0 ≤ t0)

/-- Action of agent 2 (`θ₁ ≥ upd 0 (act1 θ₀)`). -/
def act2 (upd : ℝ → Bool → ℝ) (t0 t1 : ℝ) : Bool := decide (upd 0 (act1 t0) ≤ t1)

/-- Action of agent 3 (`θ₂ ≥ upd (upd 0 (act1 θ₀)) (act2 upd θ₀ θ₁)`). -/
def act3 (upd : ℝ → Bool → ℝ) (t0 t1 t2 : ℝ) : Bool :=
  decide (upd (upd 0 (act1 t0)) (act2 upd t0 t1) ≤ t2)

/-- Indicator that agent 3 makes the correct decision (`act3 = (θ₀ + θ₁ + θ₂ + r ≥ 0)`). -/
def correct3Ind (upd : ℝ → Bool → ℝ) (t0 t1 t2 r : ℝ) : ℝ :=
  if act3 upd t0 t1 t2 = decide (0 ≤ t0 + t1 + t2 + r) then 1 else 0

/-- Actual normalized 3D uniform probability that agent 3 is correct given remaining sum `r`. -/
def probCorrect3Cond (upd : ℝ → Bool → ℝ) (r : ℝ) : ℝ :=
  (∫ t0 in (-1 : ℝ)..1, ∫ t1 in (-1 : ℝ)..1, ∫ t2 in (-1 : ℝ)..1,
    correct3Ind upd t0 t1 t2 r) / 8

/-- Full 3D iterated integral of `1_{t₀ + t₁ + t₂ + r ≥ 0}` on `[a₀,b₀]×[a₁,b₁]×[a₂,b₂]`. -/
private lemma integral_box3_true {a0 b0 a1 b1 a2 b2 : ℝ}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (r : ℝ) :
    (∫ t0 in a0..b0, ∫ t1 in a1..b1, ∫ t2 in a2..b2,
      if 0 ≤ t0 + t1 + t2 + r then (1 : ℝ) else 0) / 8 =
    boxProb3 a0 b0 a1 b1 a2 b2 r := by
  have h2' : ∀ t0 t1 : ℝ,
      (∫ t2 in a2..b2, if 0 ≤ t0 + t1 + t2 + r then (1 : ℝ) else 0) =
      2 * boxProb1 a2 b2 (r + t0 + t1) := by
    intro t0 t1
    have hcongr : (fun t2 : ℝ => if 0 ≤ t0 + t1 + t2 + r then (1 : ℝ) else 0) =
        (fun t2 : ℝ => if 0 ≤ t2 + (r + t0 + t1) then (1 : ℝ) else 0) := by
      ext t2; congr 1; apply propext; constructor <;> intro h <;> linarith
    rw [hcongr]
    have := boxProb1_eq_integral h2 (r + t0 + t1)
    linarith
  have h1' : ∀ t0 : ℝ,
      (∫ t1 in a1..b1, 2 * boxProb1 a2 b2 (r + t0 + t1)) =
      4 * boxProb2 a1 b1 a2 b2 (r + t0) := by
    intro t0
    rw [intervalIntegral.integral_const_mul]
    have := boxProb2_eq_integral h1 h2 (r + t0)
    linarith
  simp_rw [h2', h1', intervalIntegral.integral_const_mul]
  have := boxProb3_eq_integral h0 h1 h2 r
  linarith

/-- Complementary 3D iterated integral of `1_{¬(0 ≤ t₀ + t₁ + t₂ + r)}`. -/
private lemma integral_box3_false {a0 b0 a1 b1 a2 b2 : ℝ}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (r : ℝ) :
    (∫ t0 in a0..b0, ∫ t1 in a1..b1, ∫ t2 in a2..b2,
      if 0 ≤ t0 + t1 + t2 + r then (0 : ℝ) else 1) / 8 =
    (b0 - a0) * (b1 - a1) * (b2 - a2) / 8 - boxProb3 a0 b0 a1 b1 a2 b2 r := by
  have hint_ind : ∀ (c : ℝ),
      IntervalIntegrable (fun t2 : ℝ => if 0 ≤ t2 + c then (1 : ℝ) else 0)
        MeasureTheory.volume a2 b2 := by
    intro c
    have hind : (fun t2 : ℝ => if 0 ≤ t2 + c then (1 : ℝ) else 0) =
        Set.indicator (Set.Ici (-c)) (fun _ => (1 : ℝ)) := by
      ext t2; by_cases hx : 0 ≤ t2 + c <;> simp [hx, Set.indicator] <;> linarith
    rw [hind]
    exact ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.indicator measurableSet_Ici,
           (intervalIntegrable_const (c := (1 : ℝ))).2.indicator measurableSet_Ici⟩
  have h2' : ∀ t0 t1 : ℝ,
      (∫ t2 in a2..b2, if 0 ≤ t0 + t1 + t2 + r then (0 : ℝ) else 1) =
      (b2 - a2) - 2 * boxProb1 a2 b2 (r + t0 + t1) := by
    intro t0 t1
    have hrew : (fun t2 : ℝ => if 0 ≤ t0 + t1 + t2 + r then (0 : ℝ) else 1) =
        (fun t2 : ℝ => (1 : ℝ) - if 0 ≤ t2 + (r + t0 + t1) then (1 : ℝ) else 0) := by
      ext t2; by_cases h : 0 ≤ t0 + t1 + t2 + r
      · have : 0 ≤ t2 + (r + t0 + t1) := by linarith
        simp [h, this]
      · have : ¬(0 ≤ t2 + (r + t0 + t1)) := by linarith
        simp [h, this]
    rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const (hint_ind (r + t0 + t1)),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have := boxProb1_eq_integral h2 (r + t0 + t1)
    linarith
  have hcont1 : ∀ t0 : ℝ, Continuous (fun t1 : ℝ => 2 * boxProb1 a2 b2 (r + t0 + t1)) := by
    intro t0; unfold boxProb1 posPart; fun_prop
  have h1' : ∀ t0 : ℝ,
      (∫ t1 in a1..b1, (b2 - a2) - 2 * boxProb1 a2 b2 (r + t0 + t1)) =
      (b1 - a1) * (b2 - a2) - 4 * boxProb2 a1 b1 a2 b2 (r + t0) := by
    intro t0
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((hcont1 t0).intervalIntegrable a1 b1),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    have := boxProb2_eq_integral h1 h2 (r + t0)
    linarith
  have hcont2 : Continuous (fun t0 : ℝ => 4 * boxProb2 a1 b1 a2 b2 (r + t0)) := by
    unfold boxProb2 posPart; fun_prop
  simp_rw [h2', h1']
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont2.intervalIntegrable a0 b0),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  have := boxProb3_eq_integral h0 h1 h2 r
  linarith

/-- Helper: splitting an interval integral of a threshold indicator `f (decide (c ≤ x)) x`. -/
private lemma intervalIntegral_split_decide
    {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {f : Bool → ℝ → ℝ}
    (hf0 : IntervalIntegrable (f false) MeasureTheory.volume a c)
    (hf1 : IntervalIntegrable (f true) MeasureTheory.volume c b) :
    (∫ x in a..b, f (decide (c ≤ x)) x) =
      (∫ x in a..c, f false x) + (∫ x in c..b, f true x) := by
  have hae0 : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a c → f (decide (c ≤ x)) x = f false x := by
    have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ c := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne] with x hxc hx
    rw [Set.uIoc_of_le hac] at hx
    have hlt : x < c := lt_of_le_of_ne hx.2 hxc
    simp [not_le.mpr hlt]
  have hae1 : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc c b → f (decide (c ≤ x)) x = f true x := by
    filter_upwards with x hx
    rw [Set.uIoc_of_le hcb] at hx
    simp [hx.1.le]
  have hi0 : IntervalIntegrable (fun x => f (decide (c ≤ x)) x) MeasureTheory.volume a c :=
    hf0.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr (by
      filter_upwards [hae0] with x h hx; exact (h hx).symm))
  have hi1 : IntervalIntegrable (fun x => f (decide (c ≤ x)) x) MeasureTheory.volume c b :=
    hf1.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr (by
      filter_upwards [hae1] with x h hx; exact (h hx).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hi1,
      intervalIntegral.integral_congr_ae hae0,
      intervalIntegral.integral_congr_ae hae1]

/-- Helper: integrability of `correct3Ind` on the innermost coordinate `t2`. -/
private lemma integrable_bool_ind (x2 : Bool) {a b : ℝ} (c : ℝ) :
    IntervalIntegrable (fun t2 : ℝ => if x2 = decide (0 ≤ t2 + c) then (1 : ℝ) else 0)
      MeasureTheory.volume a b := by
  have hind_true : IntervalIntegrable (fun t2 : ℝ => if 0 ≤ t2 + c then (1 : ℝ) else 0)
      MeasureTheory.volume a b := by
    have hind : (fun t2 : ℝ => if 0 ≤ t2 + c then (1 : ℝ) else 0) =
        Set.indicator (Set.Ici (-c)) (fun _ => (1 : ℝ)) := by
      ext t2; by_cases hx : 0 ≤ t2 + c <;> simp [hx, Set.indicator] <;> linarith
    rw [hind]
    exact ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.indicator measurableSet_Ici,
           (intervalIntegrable_const (c := (1 : ℝ))).2.indicator measurableSet_Ici⟩
  cases x2
  · have : (fun t2 : ℝ => if false = decide (0 ≤ t2 + c) then (1 : ℝ) else 0) =
        (fun t2 : ℝ => (1 : ℝ) - if 0 ≤ t2 + c then (1 : ℝ) else 0) := by
      ext t2; by_cases h : 0 ≤ t2 + c <;> simp [h]
    rw [this]; exact intervalIntegrable_const.sub hind_true
  · simpa using hind_true

/-- Helper: exact evaluation of a single 3D box leaf for action `x2 : Bool`. -/
private def leafBox3 (x2 : Bool) (a0 b0 a1 b1 a2 b2 r : ℝ) : ℝ :=
  if x2 then boxProb3 a0 b0 a1 b1 a2 b2 r
  else (b0 - a0) * (b1 - a1) * (b2 - a2) / 8 - boxProb3 a0 b0 a1 b1 a2 b2 r

/-- Exact expansion of `probCorrect3Cond upd r` into the 8 decision-history boxes
    for any update rule `upd` whose first two thresholds lie in `[-1, 1]`. -/
private lemma probCorrect3Cond_eq_sum8 (upd : ℝ → Bool → ℝ) (r : ℝ)
    (ht1 : ∀ b : Bool, -1 ≤ upd 0 b ∧ upd 0 b ≤ 1)
    (ht2 : ∀ b0 b1 : Bool, -1 ≤ upd (upd 0 b0) b1 ∧ upd (upd 0 b0) b1 ≤ 1) :
    probCorrect3Cond upd r =
      let leaf (x0 x1 x2 : Bool) : ℝ :=
        let t1 := upd 0 x0
        let t2 := upd t1 x1
        leafBox3 x2
          (if x0 then 0 else -1) (if x0 then 1 else 0)
          (if x1 then t1 else -1) (if x1 then 1 else t1)
          (if x2 then t2 else -1) (if x2 then 1 else t2) r
      (leaf false false false + leaf false false true +
       leaf false true false  + leaf false true true) +
      (leaf true false false  + leaf true false true +
       leaf true true false   + leaf true true true) := by
  have hleaf_int : ∀ (x0 x1 x2 : Bool),
      let t1 := upd 0 x0; let t2 := upd t1 x1
      let a0 := if x0 then (0 : ℝ) else -1; let b0 := if x0 then (1 : ℝ) else 0
      let a1 := if x1 then t1 else -1; let b1 := if x1 then 1 else t1
      let a2 := if x2 then t2 else -1; let b2 := if x2 then 1 else t2
      (∫ t0 in a0..b0, ∫ t1' in a1..b1, ∫ t2' in a2..b2,
        if x2 = decide (0 ≤ t0 + t1' + t2' + r) then (1 : ℝ) else 0) =
      8 * leafBox3 x2 a0 b0 a1 b1 a2 b2 r := by
    intro x0 x1 x2
    have h0 : (if x0 then (0 : ℝ) else -1) ≤ (if x0 then 1 else 0) := by cases x0 <;> norm_num
    have h1 : (if x1 then upd 0 x0 else -1) ≤ (if x1 then 1 else upd 0 x0) := by
      cases x1 <;> simp [(ht1 x0).1, (ht1 x0).2]
    have h2 : (if x2 then upd (upd 0 x0) x1 else -1) ≤ (if x2 then 1 else upd (upd 0 x0) x1) := by
      cases x2 <;> simp [(ht2 x0 x1).1, (ht2 x0 x1).2]
    cases x2
    · have hrew : ∀ t0 t1' t2' : ℝ,
          (if false = decide (0 ≤ t0 + t1' + t2' + r) then (1 : ℝ) else 0) =
          (if 0 ≤ t0 + t1' + t2' + r then (0 : ℝ) else 1) := by
        intro t0 t1' t2'; by_cases h : 0 ≤ t0 + t1' + t2' + r <;> simp [h]
      simp_rw [hrew, leafBox3, Bool.false_eq_true, ite_false]
      have := integral_box3_false h0 h1 h2 r
      simp only [Bool.false_eq_true, ite_false] at this
      linarith
    · have hrew : ∀ t0 t1' t2' : ℝ,
          (if true = decide (0 ≤ t0 + t1' + t2' + r) then (1 : ℝ) else 0) =
          (if 0 ≤ t0 + t1' + t2' + r then (1 : ℝ) else 0) := by
        intro t0 t1' t2'; by_cases h : 0 ≤ t0 + t1' + t2' + r <;> simp [h]
      simp_rw [hrew, leafBox3, ite_true]
      have := integral_box3_true h0 h1 h2 r
      simp only [ite_true] at this
      linarith
  have hleaf_cont : ∀ (x0 x1 x2 : Bool),
      Continuous (fun p : ℝ × ℝ =>
        ∫ t2' in (if x2 then upd (upd 0 x0) x1 else -1)..(if x2 then 1 else upd (upd 0 x0) x1),
          if x2 = decide (0 ≤ p.1 + p.2 + t2' + r) then (1 : ℝ) else 0) := by
    intro x0 x1 x2
    have h2 : (if x2 then upd (upd 0 x0) x1 else -1) ≤ (if x2 then 1 else upd (upd 0 x0) x1) := by
      cases x2 <;> simp [(ht2 x0 x1).1, (ht2 x0 x1).2]
    have hval : (fun p : ℝ × ℝ =>
        ∫ t2' in (if x2 then upd (upd 0 x0) x1 else -1)..(if x2 then 1 else upd (upd 0 x0) x1),
          if x2 = decide (0 ≤ p.1 + p.2 + t2' + r) then (1 : ℝ) else 0) =
        fun p : ℝ × ℝ =>
          if x2 then 2 * boxProb1 (if x2 then upd (upd 0 x0) x1 else -1) (if x2 then 1 else upd (upd 0 x0) x1) (r + p.1 + p.2)
          else ((if x2 then 1 else upd (upd 0 x0) x1) - (if x2 then upd (upd 0 x0) x1 else -1)) -
            2 * boxProb1 (if x2 then upd (upd 0 x0) x1 else -1) (if x2 then 1 else upd (upd 0 x0) x1) (r + p.1 + p.2) := by
      ext p
      cases x2
      · simp only [Bool.false_eq_true, ite_false] at h2 ⊢
        have hrew : (fun t2' : ℝ => if false = decide (0 ≤ p.1 + p.2 + t2' + r) then (1 : ℝ) else 0) =
            (fun t2' : ℝ => (1 : ℝ) - if 0 ≤ t2' + (r + p.1 + p.2) then (1 : ℝ) else 0) := by
          ext t2'; by_cases h : 0 ≤ p.1 + p.2 + t2' + r
          · have : 0 ≤ t2' + (r + p.1 + p.2) := by linarith
            simp [h, this]
          · have : ¬(0 ≤ t2' + (r + p.1 + p.2)) := by linarith
            simp [h, this]
        rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const (by
              have hind : (fun t2' : ℝ => if 0 ≤ t2' + (r + p.1 + p.2) then (1 : ℝ) else 0) =
                  Set.indicator (Set.Ici (-(r + p.1 + p.2))) (fun _ => (1 : ℝ)) := by
                ext t2'; by_cases hx : 0 ≤ t2' + (r + p.1 + p.2) <;> simp [hx, Set.indicator] <;> linarith
              rw [hind]
              exact ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.indicator measurableSet_Ici,
                     (intervalIntegrable_const (c := (1 : ℝ))).2.indicator measurableSet_Ici⟩),
            intervalIntegral.integral_const, smul_eq_mul, mul_one]
        have := boxProb1_eq_integral h2 (r + p.1 + p.2)
        linarith
      · simp only [ite_true] at h2 ⊢
        have hrew : (fun t2' : ℝ => if true = decide (0 ≤ p.1 + p.2 + t2' + r) then (1 : ℝ) else 0) =
            (fun t2' : ℝ => if 0 ≤ t2' + (r + p.1 + p.2) then (1 : ℝ) else 0) := by
          ext t2'; by_cases h : 0 ≤ p.1 + p.2 + t2' + r
          · have : 0 ≤ t2' + (r + p.1 + p.2) := by linarith
            simp [h, this]
          · have : ¬(0 ≤ t2' + (r + p.1 + p.2)) := by linarith
            simp [h, this]
        rw [hrew]
        have := boxProb1_eq_integral h2 (r + p.1 + p.2)
        linarith
    rw [hval]
    cases x2 <;> (simp only [Bool.false_eq_true, ite_false, ite_true]; unfold boxProb1 posPart; fun_prop)
  -- Expand the three nested integrals using `intervalIntegral_split_decide`.
  have hstep2 : ∀ (x0 x1 : Bool) (t0 t1 : ℝ),
      (∫ t2 in (-1 : ℝ)..1,
        if decide (upd (upd 0 x0) x1 ≤ t2) = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) =
      (∫ t2 in (-1 : ℝ)..(upd (upd 0 x0) x1),
        if false = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) +
      (∫ t2 in (upd (upd 0 x0) x1)..1,
        if true = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) := by
    intro x0 x1 t0 t1
    have hcongr : ∀ b : Bool,
        (fun t2 : ℝ => if b = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) =
        (fun t2 : ℝ => if b = decide (0 ≤ t2 + (r + t0 + t1)) then (1 : ℝ) else 0) := by
      intro b; ext t2
      have heq : t0 + t1 + t2 + r = t2 + (r + t0 + t1) := by ring
      rw [heq]
    refine intervalIntegral_split_decide
      (f := fun b t2 => if b = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0)
      (ht2 x0 x1).1 (ht2 x0 x1).2 ?_ ?_
    · rw [hcongr false]; exact integrable_bool_ind false (r + t0 + t1)
    · rw [hcongr true]; exact integrable_bool_ind true (r + t0 + t1)
  have hstep1 : ∀ (x0 : Bool) (t0 : ℝ),
      (∫ t1 in (-1 : ℝ)..1, ∫ t2 in (-1 : ℝ)..1,
        if decide (upd (upd 0 x0) (decide (upd 0 x0 ≤ t1)) ≤ t2) =
            decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) =
      ((∫ t1 in (-1 : ℝ)..(upd 0 x0), ∫ t2 in (-1 : ℝ)..(upd (upd 0 x0) false),
          if false = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) +
       (∫ t1 in (-1 : ℝ)..(upd 0 x0), ∫ t2 in (upd (upd 0 x0) false)..1,
          if true = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0)) +
      ((∫ t1 in (upd 0 x0)..1, ∫ t2 in (-1 : ℝ)..(upd (upd 0 x0) true),
          if false = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) +
       (∫ t1 in (upd 0 x0)..1, ∫ t2 in (upd (upd 0 x0) true)..1,
          if true = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0)) := by
    intro x0 t0
    simp_rw [hstep2]
    have hc : ∀ (x1 x2 : Bool), Continuous (fun t1 : ℝ =>
        ∫ t2 in (if x2 then upd (upd 0 x0) x1 else -1)..(if x2 then 1 else upd (upd 0 x0) x1),
          if x2 = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) := by
      intro x1 x2
      have hcomp := (hleaf_cont x0 x1 x2).comp (continuous_const (y := t0) |>.prodMk continuous_id)
      exact hcomp
    have hcff := hc false false; simp only [Bool.false_eq_true, ite_false] at hcff
    have hcft := hc false true; simp only [ite_true] at hcft
    have hctf := hc true false; simp only [Bool.false_eq_true, ite_false] at hctf
    have hctt := hc true true; simp only [ite_true] at hctt
    have hsplit1 := intervalIntegral_split_decide
      (f := fun x1 t1 =>
        (∫ t2 in (-1 : ℝ)..(upd (upd 0 x0) x1),
          if false = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) +
        (∫ t2 in (upd (upd 0 x0) x1)..1,
          if true = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0))
      (ht1 x0).1 (ht1 x0).2
      ((hcff.add hcft).intervalIntegrable _ _)
      ((hctf.add hctt).intervalIntegrable _ _)
    rw [hsplit1]
    rw [intervalIntegral.integral_add (hcff.intervalIntegrable _ _) (hcft.intervalIntegrable _ _),
        intervalIntegral.integral_add (hctf.intervalIntegrable _ _) (hctt.intervalIntegrable _ _)]
  unfold probCorrect3Cond correct3Ind act3 act2 act1
  simp_rw [hstep1]
  have hc0 : ∀ (x0 x1 x2 : Bool), Continuous (fun t0 : ℝ =>
      ∫ t1 in (if x1 then upd 0 x0 else -1)..(if x1 then 1 else upd 0 x0),
        ∫ t2 in (if x2 then upd (upd 0 x0) x1 else -1)..(if x2 then 1 else upd (upd 0 x0) x1),
          if x2 = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) := by
    intro x0 x1 x2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hleaf_cont x0 x1 x2)
      (if x1 then upd 0 x0 else -1) (if x1 then 1 else upd 0 x0)
  have hc000 := hc0 false false false; simp only [Bool.false_eq_true, ite_false] at hc000
  have hc001 := hc0 false false true; simp only [Bool.false_eq_true, ite_false, ite_true] at hc001
  have hc010 := hc0 false true false; simp only [Bool.false_eq_true, ite_false, ite_true] at hc010
  have hc011 := hc0 false true true; simp only [ite_true] at hc011
  have hc100 := hc0 true false false; simp only [Bool.false_eq_true, ite_false] at hc100
  have hc101 := hc0 true false true; simp only [Bool.false_eq_true, ite_false, ite_true] at hc101
  have hc110 := hc0 true true false; simp only [Bool.false_eq_true, ite_false, ite_true] at hc110
  have hc111 := hc0 true true true; simp only [ite_true] at hc111
  have hsplit0 := intervalIntegral_split_decide
    (f := fun x0 t0 =>
      ((∫ t1 in (-1 : ℝ)..(upd 0 x0), ∫ t2 in (-1 : ℝ)..(upd (upd 0 x0) false),
          if false = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) +
       (∫ t1 in (-1 : ℝ)..(upd 0 x0), ∫ t2 in (upd (upd 0 x0) false)..1,
          if true = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0)) +
      ((∫ t1 in (upd 0 x0)..1, ∫ t2 in (-1 : ℝ)..(upd (upd 0 x0) true),
          if false = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0) +
       (∫ t1 in (upd 0 x0)..1, ∫ t2 in (upd (upd 0 x0) true)..1,
          if true = decide (0 ≤ t0 + t1 + t2 + r) then (1 : ℝ) else 0)))
    (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
    (((hc000.add hc001).add (hc010.add hc011)).intervalIntegrable _ _)
    (((hc100.add hc101).add (hc110.add hc111)).intervalIntegrable _ _)
  rw [hsplit0]
  have hsplit_sum4 : ∀ {a b : ℝ} {f1 f2 f3 f4 : ℝ → ℝ},
      Continuous f1 → Continuous f2 → Continuous f3 → Continuous f4 →
      (∫ x in a..b, (f1 x + f2 x) + (f3 x + f4 x)) =
      ((∫ x in a..b, f1 x) + (∫ x in a..b, f2 x)) +
      ((∫ x in a..b, f3 x) + (∫ x in a..b, f4 x)) := by
    intro a b f1 f2 f3 f4 h1 h2 h3 h4
    have h12 : Continuous (fun x => f1 x + f2 x) := h1.add h2
    have h34 : Continuous (fun x => f3 x + f4 x) := h3.add h4
    rw [intervalIntegral.integral_add (h12.intervalIntegrable a b) (h34.intervalIntegrable a b),
        intervalIntegral.integral_add (h1.intervalIntegrable a b) (h2.intervalIntegrable a b),
        intervalIntegral.integral_add (h3.intervalIntegrable a b) (h4.intervalIntegrable a b)]
  rw [hsplit_sum4 hc000 hc001 hc010 hc011,
      hsplit_sum4 hc100 hc101 hc110 hc111]
  have e000 := hleaf_int false false false
  have e001 := hleaf_int false false true
  have e010 := hleaf_int false true false
  have e011 := hleaf_int false true true
  have e100 := hleaf_int true false false
  have e101 := hleaf_int true false true
  have e110 := hleaf_int true true false
  have e111 := hleaf_int true true true
  simp only [Bool.false_eq_true, ite_false, ite_true] at e000 e001 e010 e011 e100 e101 e110 e111 ⊢
  linarith

/-- Continuity of `probCorrect3Cond upd` for any update rule with thresholds in `[-1, 1]`. -/
private lemma continuous_probCorrect3Cond (upd : ℝ → Bool → ℝ)
    (ht1 : ∀ b : Bool, -1 ≤ upd 0 b ∧ upd 0 b ≤ 1)
    (ht2 : ∀ b0 b1 : Bool, -1 ≤ upd (upd 0 b0) b1 ∧ upd (upd 0 b0) b1 ≤ 1) :
    Continuous (probCorrect3Cond upd) := by
  have heq : probCorrect3Cond upd = fun r =>
      let leaf (x0 x1 x2 : Bool) : ℝ :=
        let t1 := upd 0 x0; let t2 := upd t1 x1
        leafBox3 x2
          (if x0 then 0 else -1) (if x0 then 1 else 0)
          (if x1 then t1 else -1) (if x1 then 1 else t1)
          (if x2 then t2 else -1) (if x2 then 1 else t2) r
      (leaf false false false + leaf false false true +
       leaf false true false  + leaf false true true) +
      (leaf true false false  + leaf true false true +
       leaf true true false   + leaf true true true) := by
    ext r; exact probCorrect3Cond_eq_sum8 upd r ht1 ht2
  rw [heq]; dsimp only
  simp only [leafBox3, Bool.false_eq_true, ite_false, ite_true]
  unfold boxProb3 posPart; fun_prop

/-- Reflection symmetry of `boxProb3`: negating every box coordinate complements the halfspace probability. -/
private lemma boxProb3_neg {a0 b0 a1 b1 a2 b2 : ℝ}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (r : ℝ) :
    boxProb3 (-b0) (-a0) (-b1) (-a1) (-b2) (-a2) r =
      (b0 - a0) * (b1 - a1) * (b2 - a2) / 8 - boxProb3 a0 b0 a1 b1 a2 b2 (-r) := by
  have hneg0 : -b0 ≤ -a0 := by linarith
  have hneg1 : -b1 ≤ -a1 := by linarith
  have hneg2 : -b2 ≤ -a2 := by linarith
  have hl := integral_box3_true hneg0 hneg1 hneg2 r
  have hr := integral_box3_false h0 h1 h2 (-r)
  have hcomp2 : ∀ t0 t1 : ℝ,
      (∫ t2 in (-b2)..(-a2), if 0 ≤ -t0 + -t1 + t2 + r then (1 : ℝ) else 0) =
      (∫ t2 in a2..b2, if 0 ≤ t0 + t1 + t2 + (-r) then (0 : ℝ) else 1) := by
    intro t0 t1
    rw [← intervalIntegral.integral_comp_neg (f := fun t2 => if 0 ≤ -t0 + -t1 + t2 + r then (1 : ℝ) else 0)]
    have hcongr : ∀ᵐ t2 ∂MeasureTheory.volume, t2 ∈ Set.uIoc a2 b2 →
        (if 0 ≤ -t0 + -t1 + -t2 + r then (1 : ℝ) else 0) =
        (if 0 ≤ t0 + t1 + t2 + (-r) then (0 : ℝ) else 1) := by
      have hne : ∀ᵐ t2 ∂MeasureTheory.volume, t2 ≠ r - t0 - t1 := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with t2 hne' _
      by_cases h : 0 ≤ t0 + t1 + t2 + (-r)
      · have hgt : 0 < t0 + t1 + t2 + (-r) := lt_of_le_of_ne h (fun heq => hne' (by linarith))
        have hn : ¬(0 ≤ -t0 + -t1 + -t2 + r) := by linarith
        simp [h, hn]
      · have hp : 0 ≤ -t0 + -t1 + -t2 + r := by linarith
        simp [h, hp]
    exact intervalIntegral.integral_congr_ae hcongr
  have hcomp1 : ∀ t0 : ℝ,
      (∫ t1 in (-b1)..(-a1), ∫ t2 in (-b2)..(-a2), if 0 ≤ -t0 + t1 + t2 + r then (1 : ℝ) else 0) =
      (∫ t1 in a1..b1, ∫ t2 in a2..b2, if 0 ≤ t0 + t1 + t2 + (-r) then (0 : ℝ) else 1) := by
    intro t0
    rw [← intervalIntegral.integral_comp_neg
      (f := fun t1 => ∫ t2 in (-b2)..(-a2), if 0 ≤ -t0 + t1 + t2 + r then (1 : ℝ) else 0)]
    simp_rw [hcomp2]
  have hcomp0 :
      (∫ t0 in (-b0)..(-a0), ∫ t1 in (-b1)..(-a1), ∫ t2 in (-b2)..(-a2),
        if 0 ≤ t0 + t1 + t2 + r then (1 : ℝ) else 0) =
      (∫ t0 in a0..b0, ∫ t1 in a1..b1, ∫ t2 in a2..b2,
        if 0 ≤ t0 + t1 + t2 + (-r) then (0 : ℝ) else 1) := by
    rw [← intervalIntegral.integral_comp_neg
      (f := fun t0 => ∫ t1 in (-b1)..(-a1), ∫ t2 in (-b2)..(-a2),
        if 0 ≤ t0 + t1 + t2 + r then (1 : ℝ) else 0)]
    simp_rw [hcomp1]
  linarith

/-- **Model-to-formula bridge:** for every remaining signal sum `r ∈ ℝ`, the difference
    between the actual 3D uniform probability that agent 3 is correct under `E_U` and
    under `E_{U'}` equals `diff3 r` identically. -/
theorem probCorrect3Cond_sub_eq_diff3 (r : ℝ) :
    probCorrect3Cond nextEU r - probCorrect3Cond nextEUp r = diff3 r := by
  have heu := probCorrect3Cond_eq_sum8 nextEU r
    (by intro b; cases b <;> (unfold nextEU; norm_num))
    (by intro b0 b1; cases b0 <;> cases b1 <;> (unfold nextEU; norm_num))
  have heup := probCorrect3Cond_eq_sum8 nextEUp r
    (by intro b; cases b <;> (unfold nextEUp; norm_num))
    (by intro b0 b1; cases b0 <;> cases b1 <;> (unfold nextEUp; norm_num))
  rw [heu, heup]
  -- Simplify all threshold numbers for `nextEU` and `nextEUp`.
  simp only [nextEU, nextEUp, leafBox3, Bool.false_eq_true, ↓reduceIte]
  norm_num only
  -- Split `boxProb3` over the discrepancy intervals in `t2`.
  have s1 : boxProb3 0 1 (-1 / 2) 1 (-3 / 4) 1 r =
      boxProb3 0 1 (-1 / 2) 1 (-3 / 4) (-5 / 8) r + boxProb3 0 1 (-1 / 2) 1 (-5 / 8) 1 r := by
    unfold boxProb3; ring
  have s2 : boxProb3 0 1 (-1 / 2) 1 (-1) (-5 / 8) r =
      boxProb3 0 1 (-1 / 2) 1 (-1) (-3 / 4) r + boxProb3 0 1 (-1 / 2) 1 (-3 / 4) (-5 / 8) r := by
    unfold boxProb3; ring
  have s3 : boxProb3 0 1 (-1) (-1 / 2) (1 / 4) 1 r =
      boxProb3 0 1 (-1) (-1 / 2) (1 / 4) (5 / 8) r + boxProb3 0 1 (-1) (-1 / 2) (5 / 8) 1 r := by
    unfold boxProb3; ring
  have s4 : boxProb3 0 1 (-1) (-1 / 2) (-1) (5 / 8) r =
      boxProb3 0 1 (-1) (-1 / 2) (-1) (1 / 4) r + boxProb3 0 1 (-1) (-1 / 2) (1 / 4) (5 / 8) r := by
    unfold boxProb3; ring
  have s5 : boxProb3 (-1) 0 (1 / 2) 1 (-5 / 8) 1 r =
      boxProb3 (-1) 0 (1 / 2) 1 (-5 / 8) (-1 / 4) r + boxProb3 (-1) 0 (1 / 2) 1 (-1 / 4) 1 r := by
    unfold boxProb3; ring
  have s6 : boxProb3 (-1) 0 (1 / 2) 1 (-1) (-1 / 4) r =
      boxProb3 (-1) 0 (1 / 2) 1 (-1) (-5 / 8) r + boxProb3 (-1) 0 (1 / 2) 1 (-5 / 8) (-1 / 4) r := by
    unfold boxProb3; ring
  have s7 : boxProb3 (-1) 0 (-1) (1 / 2) (5 / 8) 1 r =
      boxProb3 (-1) 0 (-1) (1 / 2) (5 / 8) (3 / 4) r + boxProb3 (-1) 0 (-1) (1 / 2) (3 / 4) 1 r := by
    unfold boxProb3; ring
  have s8 : boxProb3 (-1) 0 (-1) (1 / 2) (-1) (3 / 4) r =
      boxProb3 (-1) 0 (-1) (1 / 2) (-1) (5 / 8) r + boxProb3 (-1) 0 (-1) (1 / 2) (5 / 8) (3 / 4) r := by
    unfold boxProb3; ring
  -- Reflect the two negative-`t₀` discrepancy strips onto the positive-`t₀` strips.
  have n1 : boxProb3 (-1) 0 (1 / 2) 1 (-5 / 8) (-1 / 4) r =
      3 / 128 - boxProb3 0 1 (-1) (-1 / 2) (1 / 4) (5 / 8) (-r) := by
    have h := boxProb3_neg (a0 := 0) (b0 := 1) (a1 := -1) (b1 := -1 / 2)
      (a2 := 1 / 4) (b2 := 5 / 8) (by norm_num) (by norm_num) (by norm_num) r
    norm_num at h; simpa only [neg_div] using h
  have n2 : boxProb3 (-1) 0 (-1) (1 / 2) (5 / 8) (3 / 4) r =
      3 / 128 - boxProb3 0 1 (-1 / 2) 1 (-3 / 4) (-5 / 8) (-r) := by
    have h := boxProb3_neg (a0 := 0) (b0 := 1) (a1 := -1 / 2) (b1 := 1)
      (a2 := -3 / 4) (b2 := -5 / 8) (by norm_num) (by norm_num) (by norm_num) r
    norm_num at h; simpa only [neg_div] using h
  unfold diff3
  linarith

/-- **All-`N ≥ 3` theorem (actual uniform product measure on `[-1, 1]^{N-3}`):**
    For EVERY economy size `N ≥ 3`, the ex ante probability that agent 3 makes the
    correct decision is strictly higher in `E_U` than in `E_{U'}`!
    (For `N = 3`, `rest` is empty and the gap equals `diff3 0 = 131 / 6144 > 0`.) -/
theorem agent3_EU_gt_EUp (N : ℕ) (hN : 3 ≤ N) :
    (∫ rest : Fin (N - 3) → ℝ in Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1),
      probCorrect3Cond nextEUp (∑ i : Fin (N - 3), rest i)) / (2 : ℝ) ^ (N - 3) <
    (∫ rest : Fin (N - 3) → ℝ in Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1),
      probCorrect3Cond nextEU (∑ i : Fin (N - 3), rest i)) / (2 : ℝ) ^ (N - 3) := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ (N - 3) := by positivity
  let K : Set (Fin (N - 3) → ℝ) := Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hcont_eu : Continuous (fun rest : Fin (N - 3) → ℝ =>
      probCorrect3Cond nextEU (∑ i : Fin (N - 3), rest i)) :=
    (continuous_probCorrect3Cond nextEU
      (by intro b; cases b <;> (unfold nextEU; norm_num))
      (by intro b0 b1; cases b0 <;> cases b1 <;> (unfold nextEU; norm_num))).comp (by fun_prop)
  have hcont_eup : Continuous (fun rest : Fin (N - 3) → ℝ =>
      probCorrect3Cond nextEUp (∑ i : Fin (N - 3), rest i)) :=
    (continuous_probCorrect3Cond nextEUp
      (by intro b; cases b <;> (unfold nextEUp; norm_num))
      (by intro b0 b1; cases b0 <;> cases b1 <;> (unfold nextEUp; norm_num))).comp (by fun_prop)
  have hint_eu : MeasureTheory.IntegrableOn
      (fun rest : Fin (N - 3) → ℝ => probCorrect3Cond nextEU (∑ i, rest i)) K :=
    hcont_eu.continuousOn.integrableOn_compact hK
  have hint_eup : MeasureTheory.IntegrableOn
      (fun rest : Fin (N - 3) → ℝ => probCorrect3Cond nextEUp (∑ i, rest i)) K :=
    hcont_eup.continuousOn.integrableOn_compact hK
  rw [← sub_pos, ← sub_div]
  apply div_pos _ hden
  rw [← MeasureTheory.integral_sub hint_eu hint_eup]
  simp_rw [probCorrect3Cond_sub_eq_diff3]
  have hcont_d : Continuous diff3 := by unfold diff3 boxProb3 posPart; fun_prop
  have hcont_f : Continuous (fun rest : Fin (N - 3) → ℝ => diff3 (∑ i : Fin (N - 3), rest i)) :=
    hcont_d.comp (by fun_prop)
  have hint : MeasureTheory.IntegrableOn (fun rest : Fin (N - 3) → ℝ => diff3 (∑ i, rest i)) K :=
    hcont_f.continuousOn.integrableOn_compact hK
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun rest => diff3_nonneg _)) hint]
  -- Support contains the nonempty open box `(-1/(N-2), 1/(N-2))^{N-3} ⊆ K`.
  let δ : ℝ := 1 / (N - 2 : ℝ)
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < (N - 2 : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact div_pos one_pos this
  have hδ_le1 : δ ≤ 1 := by
    have : (1 : ℝ) ≤ (N - 2 : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact div_le_one_of_le₀ this (by linarith)
  let U : Set (Fin (N - 3) → ℝ) := Set.univ.pi (fun _ => Set.Ioo (-δ) δ)
  have hU_sub : U ⊆ Function.support (fun rest : Fin (N - 3) → ℝ => diff3 (∑ i, rest i)) ∩ K := by
    intro rest hrest
    refine ⟨?_, fun i _ => ⟨by linarith [(hrest i (Set.mem_univ i)).1],
                           by linarith [(hrest i (Set.mem_univ i)).2]⟩⟩
    have habs : |∑ i : Fin (N - 3), rest i| < 11 / 8 := by
      calc |∑ i : Fin (N - 3), rest i|
          ≤ ∑ i : Fin (N - 3), |rest i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (N - 3), δ :=
            Finset.sum_le_sum (fun i _ => (abs_lt.mpr (hrest i (Set.mem_univ i))).le)
        _ = (N - 3 : ℕ) * δ := by simp
        _ < 11 / 8 := by
            have hcast : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := by
              rw [Nat.cast_sub hN]; norm_num
            rw [hcast]
            have hpos2 : (0 : ℝ) < (N : ℝ) - 2 := by
              have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              linarith
            simp only [δ, ← div_eq_mul_one_div]
            have hlt1 : ((N : ℝ) - 3) / ((N : ℝ) - 2) < 1 := (div_lt_one hpos2).mpr (by linarith)
            linarith
    exact (diff3_pos_of_abs_lt _ habs).ne'
  have hU_pos : 0 < MeasureTheory.volume U := by
    rw [MeasureTheory.volume_pi_pi, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne')
  exact lt_of_lt_of_le hU_pos (MeasureTheory.measure_mono hU_sub)

/-- **Concrete non-vacuous instantiations:** `agent3_EU_gt_EUp` at `N = 3` and `N = 4`,
    and `diff3_pos_of_abs_lt` / `diff3_zero_of_abs_ge` on concrete values. -/
example : 0 < diff3 0 ∧ 0 < diff3 (1 / 2) ∧ 0 < diff3 1 ∧ 0 < diff3 (5 / 4) ∧ diff3 (11 / 8) = 0 :=
  ⟨diff3_pos_of_abs_lt 0 (by norm_num),
   diff3_pos_of_abs_lt (1 / 2) (by norm_num),
   diff3_pos_of_abs_lt 1 (by norm_num),
   diff3_pos_of_abs_lt (5 / 4) (by norm_num),
   diff3_zero_of_abs_ge (11 / 8) (by norm_num)⟩

example :
    ((∫ rest : Fin (3 - 3) → ℝ in Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1),
        probCorrect3Cond nextEUp (∑ i : Fin (3 - 3), rest i)) / (2 : ℝ) ^ (3 - 3) <
     (∫ rest : Fin (3 - 3) → ℝ in Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1),
        probCorrect3Cond nextEU (∑ i : Fin (3 - 3), rest i)) / (2 : ℝ) ^ (3 - 3)) ∧
    ((∫ rest : Fin (4 - 3) → ℝ in Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1),
        probCorrect3Cond nextEUp (∑ i : Fin (4 - 3), rest i)) / (2 : ℝ) ^ (4 - 3) <
     (∫ rest : Fin (4 - 3) → ℝ in Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1),
        probCorrect3Cond nextEU (∑ i : Fin (4 - 3), rest i)) / (2 : ℝ) ^ (4 - 3)) :=
  ⟨agent3_EU_gt_EUp 3 (by norm_num), agent3_EU_gt_EUp 4 (by norm_num)⟩

end
end CelenKariv2004

#print axioms CelenKariv2004.diff3_symm
#print axioms CelenKariv2004.diff3_zero
#print axioms CelenKariv2004.diff3_zero_of_abs_ge
#print axioms CelenKariv2004.diff3_pos_of_abs_lt
#print axioms CelenKariv2004.diff3_nonneg
#print axioms CelenKariv2004.hasDerivAt_posPart_pow
#print axioms CelenKariv2004.boxProb1_eq_integral
#print axioms CelenKariv2004.boxProb2_eq_integral
#print axioms CelenKariv2004.boxProb3_eq_integral
#print axioms CelenKariv2004.probCorrect3Cond_sub_eq_diff3
#print axioms CelenKariv2004.agent3_EU_gt_EUp
#print axioms CelenKariv2004.exact_N2
#print axioms CelenKariv2004.exact_N3
#print axioms CelenKariv2004.exact_N4
