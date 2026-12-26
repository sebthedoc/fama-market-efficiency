import Mathlib.Tactic

/-!
# Čertík (2026), arXiv:2611.00855: PPAD-hardness of `(D)-(1/9)` on `R(2)`

**Part settled:** the single value `E = 1/9` of Section 13, item 5 (pp. 47–48).
The open question asks for every rational `E ∈ [1/9, 1/5)` on `R(2)` (held degree at most 2)
whether `(D)-E` is in `FP` or `PPAD`-complete. Here we construct a complete, explicit,
polynomial-size reduction from **Pure-Circuit** (with gate set `{NAND, PURIFY}`) to
`(D)-(1/9)` on `R(2)`, and prove its soundness **as a whole reduction** in Lean.

## How PPAD-completeness enters (cited theorems, NOT Lean assumptions)
- **PPAD-hardness:** Pure-Circuit with gate set `{NAND, PURIFY}` is PPAD-complete
  (Deligkas, Fearnley, Hollender, Melissourgos, FOCS 2022, `arXiv:2209.15149`; cited as
  Theorem 2.4 in `arXiv:2611.00855`). Our Lean theorem `reduction_sound` proves that every
  `(D)-(1/9)` clearing vector of `reduceNet pc` decodes in linear time to a valid Pure-Circuit
  solution of `pc`. Together with the cited PPAD-hardness of Pure-Circuit and the linear-time
  construction (`reduceNet`), `(D)-(1/9)` on `R(2)` is **PPAD-hard**.
- **PPAD-membership:** Every network of `R(2)` is non-degenerate (Definition 2.5), so
  `(D)-(1/9)` on `R(2)` lies in PPAD by the cited membership result in `arXiv:2611.00855`
  (Theorem 8.2, p. 32). Combining hardness and membership, `(D)-(1/9)` on `R(2)` is
  **PPAD-complete** (and hence admits no polynomial-time algorithm unless `PPAD = FP`).

## Encoding agreement & fan-out
- Decoding (Theorem 8.2 of `arXiv:2611.00855`): `1 ↦ x = 0`, `0 ↦ x ≥ 1 - E = 8/9`, `⊥` otherwise.
  The pure sets `{0}` and `[8/9, 1]` are disjoint.
- Every gate (`NAND`, `PURIFY`, and also `NOT`, `COPY` for `E ≤ 1/9`) uses this exact encoding.
- In `R(2)` (Definition 2.5), held degree limits `|N_b| ≤ 2` (contracts *held* by `b`), not the
  number of banks *referencing* `b`; fan-out is unrestricted. Each unit CDS gets its own funded
  writer with `e_w = 3 > 1 + E = 10/9` (max liability 1), and the creditor `z` has `e_z = 1 > 0`.
-/

/-! ### 1. The `(D)-E` condition and `R(2)` networks -/

/-- The `(D)-E` condition at a single core bank with default `x` and assets `S`
    (Lemma 2.6(b), arXiv:2611.00855, p. 13). -/
def BankOK (E S x : ℚ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ |x - max 0 (1 - S)| ≤ E ∧ (S ≥ 1 + E → x = 0)

lemma bank_lo {E S x s : ℚ} (h : BankOK E S x) (hS : S ≤ s) :
    1 - E - s ≤ x := by
  have habs := (abs_le.mp h.2.2.1).1
  have hmax : 1 - S ≤ max 0 (1 - S) := le_max_right _ _
  linarith

lemma bank_up_max {E S x s : ℚ} (hE : 0 ≤ E) (h : BankOK E S x) (hS : s ≤ S) :
    x ≤ max E (1 + E - s) := by
  by_cases h2 : S ≥ 1 + E
  · have hx0 := h.2.2.2 h2
    exact le_trans (by linarith) (le_max_left E _)
  · push Not at h2
    by_cases h1 : S ≤ 1
    · have habs := (abs_le.mp h.2.2.1).2
      have hmax : max 0 (1 - S) = 1 - S := max_eq_right (by linarith)
      rw [hmax] at habs
      exact le_trans (by linarith) (le_max_right E _)
    · push Not at h1
      have habs := (abs_le.mp h.2.2.1).2
      have hmax : max 0 (1 - S) = 0 := max_eq_left (by linarith)
      rw [hmax] at habs
      exact le_trans (by linarith) (le_max_left E _)

lemma bank_up_le {E S x s : ℚ} (hE : 0 ≤ E) (h : BankOK E S x) (hS : s ≤ S) (hs : s ≤ 1) :
    x ≤ 1 + E - s := by
  have := bank_up_max hE h hS
  rwa [max_eq_right (by linarith)] at this

lemma bank_sol {E S x : ℚ} (h : BankOK E S x) (hS : 1 + E ≤ S) : x = 0 :=
  h.2.2.2 hS

lemma bank_res0 {E S x : ℚ} (h : BankOK E S x) (hS : S = 0) : 1 - E ≤ x := by
  have := bank_lo h (le_of_eq hS)
  linarith

/-- Core-bank multigraph of an `R(2)` network (Definition 2.5): each core bank holds
    a list of at most 2 references to other core banks (repetitions allowed). -/
structure R2Net (B : Type) where
  refs : B → List B
  deg_le_two : ∀ b, (refs b).length ≤ 2
  no_self : ∀ b, b ∉ refs b

/-- A default vector `x` satisfies `(D)-E` on every core bank of `net`. -/
def IsDE (E : ℚ) {B : Type} (net : R2Net B) (x : B → ℚ) : Prop :=
  ∀ b, BankOK E ((net.refs b).map x).sum (x b)

/-! ### 2. Pure-Circuit with gate set `{NAND, PURIFY}` -/

inductive Tri where
  | zero
  | one
  | bot
  deriving DecidableEq, Repr

/-- Decoding of Theorem 8.2: `0 ↦ 1`, `[1-E, 1] ↦ 0`, otherwise `⊥`. -/
def decode (E : ℚ) (v : ℚ) : Tri :=
  if v = 0 then Tri.one
  else if 1 - E ≤ v then Tri.zero
  else Tri.bot

lemma decode_one {E v : ℚ} (hv : v = 0) : decode E v = Tri.one := by
  simp [decode, hv]

lemma decode_zero {E v : ℚ} (hE : E < 1) (hv : 1 - E ≤ v) : decode E v = Tri.zero := by
  have hne : v ≠ 0 := by linarith
  simp [decode, hne, hv]

lemma decode_eq_zero_mp {E v : ℚ} (h : decode E v = Tri.zero) : 1 - E ≤ v := by
  unfold decode at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

lemma decode_eq_one_mp {E v : ℚ} (h : decode E v = Tri.one) : v = 0 := by
  unfold decode at h
  split at h
  · assumption
  · split at h <;> cases h

/-- Pure-Circuit gate: either `NAND(u, v; w)` or `PURIFY(u; v, w)`. -/
inductive Gate (N : Type) where
  | nand (u v w : N)
  | purify (u v w : N)
  deriving DecidableEq, Repr

def Gate.distinct {N : Type} : Gate N → Prop
  | .nand u v w => u ≠ v ∧ u ≠ w ∧ v ≠ w
  | .purify u v w => u ≠ v ∧ u ≠ w ∧ v ≠ w

def Gate.outputs {N : Type} : Gate N → List N
  | .nand _ _ w => [w]
  | .purify _ v w => [v, w]

def Gate.valid {N : Type} (α : N → Tri) : Gate N → Prop
  | .nand u v w =>
      (α u = .zero ∨ α v = .zero → α w = .one) ∧
      (α u = .one ∧ α v = .one → α w = .zero)
  | .purify u v w =>
      (α u = .zero → α v = .zero ∧ α w = .zero) ∧
      (α u = .one → α v = .one ∧ α w = .one) ∧
      (α v = .zero ∨ α w = .one)

/-- A Pure-Circuit instance on node set `Fin n` with pairwise distinct nodes per gate
    and every node appearing as the output of at most one gate. -/
structure PureCircuit where
  n : ℕ
  gates : List (Gate (Fin n))
  gate_distinct : ∀ g ∈ gates, g.distinct
  outputs_nodup : (gates.flatMap Gate.outputs).Nodup

def PureCircuit.Valid (pc : PureCircuit) (α : Fin pc.n → Tri) : Prop :=
  ∀ g ∈ pc.gates, g.valid α

/-! ### 3. Gadget lemmas: Restorer, NAND, NOT, COPY (`0 < E ≤ 5/39`) and PURIFY (`E = 1/9`) -/

/-- 5-bank held-degree-≤2 restorer `R(a)`:
    `p=[a,a], q=[a], r=[p,q], s=[r,r], t=[s,s]`. -/
structure RestorerOK (E xa xp xq xr xs xt : ℚ) : Prop where
  hp : BankOK E (2 * xa) xp
  hq : BankOK E xa xq
  hr : BankOK E (xp + xq) xr
  hs : BankOK E (2 * xr) xs
  ht : BankOK E (2 * xs) xt

theorem restorer_zero_exact {E xa xp xq xr xs xt : ℚ}
    (hE0 : 0 < E) (hE : E ≤ 5 / 39)
    (hR : RestorerOK E xa xp xq xr xs xt)
    (ha : xa ≤ 2 * E) :
    xt = 0 := by
  have hxp : 1 - 5 * E ≤ xp := by
    have := bank_lo hR.hp (show 2 * xa ≤ 4 * E by linarith)
    linarith
  have hxq : 1 - 3 * E ≤ xq := by
    have := bank_lo hR.hq ha
    linarith
  have hSr : 2 - 8 * E ≤ xp + xq := by linarith
  by_cases hE9 : E ≤ 1 / 9
  · have hxr0 : xr = 0 := bank_sol hR.hr (by linarith)
    have hxs : 1 - E ≤ xs := bank_res0 hR.hs (by linarith)
    exact bank_sol hR.ht (by linarith)
  · push Not at hE9
    have hxr_b : xr ≤ max E (9 * E - 1) := by
      have := bank_up_max (le_of_lt hE0) hR.hr hSr
      exact le_trans this (max_le_max_left E (by linarith))
    rcases le_max_iff.mp hxr_b with hxr_E | hxr_9E
    · have hxs : 1 - 3 * E ≤ xs := by
        have := bank_lo hR.hs (show 2 * xr ≤ 2 * E by linarith)
        linarith
      exact bank_sol hR.ht (by linarith)
    · have hxs : 3 - 19 * E ≤ xs := by
        have := bank_lo hR.hs (show 2 * xr ≤ 18 * E - 2 by linarith)
        linarith
      exact bank_sol hR.ht (by linarith)

theorem restorer_one_exact {E xa xp xq xr xs xt : ℚ}
    (hE0 : 0 < E) (hE : E ≤ 1 / 7)
    (hR : RestorerOK E xa xp xq xr xs xt)
    (ha : 1 - E ≤ xa) :
    xs = 0 ∧ 1 - E ≤ xt := by
  have hxp : xp = 0 := bank_sol hR.hp (by linarith)
  have hxq : xq ≤ 2 * E := by
    have := bank_up_le (le_of_lt hE0) hR.hq ha (by linarith)
    linarith
  have hxr : 1 - 3 * E ≤ xr := by
    have := bank_lo hR.hr (show xp + xq ≤ 2 * E by linarith)
    linarith
  have hxs : xs = 0 := bank_sol hR.hs (by linarith)
  have hxt : 1 - E ≤ xt := bank_res0 hR.ht (by linarith)
  exact ⟨hxs, hxt⟩

theorem nand_spec {E xu xv xg xp xq xr xs xw : ℚ}
    (hE0 : 0 < E) (hE : E ≤ 5 / 39)
    (hu0 : 0 ≤ xu) (hv0 : 0 ≤ xv)
    (hg : BankOK E (xu + xv) xg)
    (hR : RestorerOK E xg xp xq xr xs xw) :
    (xu = 0 ∧ xv = 0 → 1 - E ≤ xw) ∧
    ((1 - E ≤ xu ∨ 1 - E ≤ xv) → xw = 0) := by
  constructor
  · rintro ⟨hu, hv⟩
    have hxg : 1 - E ≤ xg := bank_res0 hg (by linarith)
    exact (restorer_one_exact hE0 (by linarith) hR hxg).2
  · rintro (hu | hv)
    · have hS : 1 - E ≤ xu + xv := by linarith
      have hxg : xg ≤ 2 * E := by
        have := bank_up_le (le_of_lt hE0) hg hS (by linarith)
        linarith
      exact restorer_zero_exact hE0 hE hR hxg
    · have hS : 1 - E ≤ xu + xv := by linarith
      have hxg : xg ≤ 2 * E := by
        have := bank_up_le (le_of_lt hE0) hg hS (by linarith)
        linarith
      exact restorer_zero_exact hE0 hE hR hxg

theorem not_spec_le_e19 {E xu xp xq xr xs xt : ℚ}
    (hE0 : 0 < E) (hE : E ≤ 1 / 9)
    (hR : RestorerOK E xu xp xq xr xs xt) :
    (xu = 0 → 1 - E ≤ xs) ∧ (1 - E ≤ xu → xs = 0) := by
  constructor
  · intro hu
    have hxp : 1 - E ≤ xp := bank_res0 hR.hp (by linarith)
    have hxq : 1 - E ≤ xq := bank_res0 hR.hq hu
    have hxr : xr = 0 := bank_sol hR.hr (by linarith)
    exact bank_res0 hR.hs (by linarith)
  · intro hu
    exact (restorer_one_exact hE0 (by linarith) hR hu).1

theorem copy_spec {E xu xp xq xr xs xt : ℚ}
    (hE0 : 0 < E) (hE : E ≤ 5 / 39)
    (hR : RestorerOK E xu xp xq xr xs xt) :
    (xu = 0 → xt = 0) ∧ (1 - E ≤ xu → 1 - E ≤ xt) := by
  constructor
  · intro hu
    exact restorer_zero_exact hE0 hE hR (by linarith)
  · intro hu
    exact (restorer_one_exact hE0 (by linarith) hR hu).2

/-- 6+1-bank `PURIFY` `v`-arm at `E = 1/9` with threshold `θ = 7/18`:
    `a=[u,u], b=[a], c=[b,b], d=[u,b], e=[c,d], f=[e,e], v=[f,f]`. -/
theorem purify_v_arm_e19_full {xu xa xb xc xd xe xf xv : ℚ}
    (ha : BankOK (1 / 9) (2 * xu) xa)
    (hb : BankOK (1 / 9) xa xb)
    (hc : BankOK (1 / 9) (2 * xb) xc)
    (hd : BankOK (1 / 9) (xu + xb) xd)
    (he : BankOK (1 / 9) (xc + xd) xe)
    (hf : BankOK (1 / 9) (2 * xe) xf)
    (hv : BankOK (1 / 9) (2 * xf) xv) :
    (xu = 0 → xv = 0) ∧ (7 / 18 ≤ xu → 8 / 9 ≤ xv) := by
  constructor
  · intro hu
    have hxa : 8 / 9 ≤ xa := by linarith [bank_res0 ha (by linarith)]
    have hxb : xb ≤ 2 / 9 := by linarith [bank_up_le (by norm_num) hb hxa (by norm_num)]
    have hxc : 4 / 9 ≤ xc := by linarith [bank_lo hc (show 2 * xb ≤ 4 / 9 by linarith)]
    have hxd : 6 / 9 ≤ xd := by linarith [bank_lo hd (show xu + xb ≤ 2 / 9 by linarith)]
    have hxe : xe = 0 := bank_sol he (by linarith)
    have hxf : 8 / 9 ≤ xf := by linarith [bank_res0 hf (by linarith)]
    exact bank_sol hv (by linarith)
  · intro hu
    have hxa : xa ≤ 1 / 3 := by linarith [bank_up_le (by norm_num) ha (show 7 / 9 ≤ 2 * xu by linarith) (by norm_num)]
    have hxb : 5 / 9 ≤ xb := by linarith [bank_lo hb hxa]
    have hxc : xc = 0 := bank_sol hc (by linarith)
    have hxd : xd ≤ 1 / 6 := by linarith [bank_up_le (by norm_num) hd (show 17 / 18 ≤ xu + xb by linarith) (by norm_num)]
    have hxe : 13 / 18 ≤ xe := by linarith [bank_lo he (show xc + xd ≤ 1 / 6 by linarith)]
    have hxf : xf = 0 := bank_sol hf (by linarith)
    linarith [bank_res0 hv (by linarith)]

/-- 7+1-bank `PURIFY` `w`-arm at `E = 1/9` with threshold `θ = 7/18`:
    `a=[u], b=[a,a], c=[b,b], d=[c,c], e=[u,b], f=[c,e], g=[d,f], w=[g,g]`. -/
theorem purify_w_arm_e19_full {xu xa xb xc xd xe xf xg xw : ℚ}
    (ha : BankOK (1 / 9) xu xa)
    (hb : BankOK (1 / 9) (2 * xa) xb)
    (hc : BankOK (1 / 9) (2 * xb) xc)
    (hd : BankOK (1 / 9) (2 * xc) xd)
    (he : BankOK (1 / 9) (xu + xb) xe)
    (hf : BankOK (1 / 9) (xc + xe) xf)
    (hg : BankOK (1 / 9) (xd + xf) xg)
    (hw : BankOK (1 / 9) (2 * xg) xw) :
    (8 / 9 ≤ xu → 8 / 9 ≤ xw) ∧ (xu ≤ 7 / 18 → xw = 0) := by
  constructor
  · intro hu
    have hxa : xa ≤ 2 / 9 := by linarith [bank_up_le (by norm_num) ha hu (by norm_num)]
    have hxb : 4 / 9 ≤ xb := by linarith [bank_lo hb (show 2 * xa ≤ 4 / 9 by linarith)]
    have hxc : xc ≤ 2 / 9 := by linarith [bank_up_le (by norm_num) hc (show 8 / 9 ≤ 2 * xb by linarith) (by norm_num)]
    have hxd : 4 / 9 ≤ xd := by linarith [bank_lo hd (show 2 * xc ≤ 4 / 9 by linarith)]
    have hxe : xe = 0 := bank_sol he (by linarith)
    have hxf : 2 / 3 ≤ xf := by linarith [bank_lo hf (show xc + xe ≤ 2 / 9 by linarith)]
    have hxg : xg = 0 := bank_sol hg (by linarith)
    linarith [bank_res0 hw (by linarith)]
  · intro hu
    have hxa : 1 / 2 ≤ xa := by linarith [bank_lo ha hu]
    have hxb : xb ≤ 1 / 9 := by linarith [bank_up_le (by norm_num) hb (show 1 ≤ 2 * xa by linarith) (by norm_num)]
    have hxc : 2 / 3 ≤ xc := by linarith [bank_lo hc (show 2 * xb ≤ 2 / 9 by linarith)]
    have hxd : xd = 0 := bank_sol hd (by linarith)
    have hxe : 7 / 18 ≤ xe := by linarith [bank_lo he (show xu + xb ≤ 1 / 2 by linarith)]
    have hxf : xf ≤ 1 / 9 := by
      have := bank_up_max (by norm_num) hf (show 19 / 18 ≤ xc + xe by linarith)
      have hmax : max (1 / 9 : ℚ) (1 + 1 / 9 - 19 / 18) = 1 / 9 := max_eq_left (by norm_num)
      linarith
    have hxg : 7 / 9 ≤ xg := by linarith [bank_lo hg (show xd + xf ≤ 1 / 9 by linarith)]
    exact bank_sol hw (by linarith)

/-! ### 4. Complete reduction from Pure-Circuit to `(D)-(1/9)` on `R(2)` -/

/-- Core banks of `reduceNet pc`: every Pure-Circuit node `Fin pc.n`, plus
    13 fresh internal banks per gate `i : Fin pc.gates.length`. -/
abbrev Bank (pc : PureCircuit) : Type :=
  Fin pc.n ⊕ (Fin pc.gates.length × Fin 13)

/-- References for the internal bank `(i, k)` of gate `i`. -/
def internalRefs (pc : PureCircuit) (i : Fin pc.gates.length) (k : Fin 13) : List (Bank pc) :=
  let loc (j : Fin 13) : Bank pc := Sum.inr (i, j)
  match pc.gates.get i with
  | .nand u v _ =>
      match k.val with
      | 0 => [Sum.inl u, Sum.inl v]   -- g
      | 1 => [loc 0, loc 0]           -- p
      | 2 => [loc 0]                  -- q
      | 3 => [loc 1, loc 2]           -- r
      | 4 => [loc 3, loc 3]           -- s
      | _ => []
  | .purify u _ _ =>
      match k.val with
      -- v-arm (indices 0..5)
      | 0 => [Sum.inl u, Sum.inl u]   -- av
      | 1 => [loc 0]                  -- bv
      | 2 => [loc 1, loc 1]           -- cv
      | 3 => [Sum.inl u, loc 1]       -- dv
      | 4 => [loc 2, loc 3]           -- ev
      | 5 => [loc 4, loc 4]           -- fv
      -- w-arm (indices 6..12)
      | 6 => [Sum.inl u]              -- aw
      | 7 => [loc 6, loc 6]           -- bw
      | 8 => [loc 7, loc 7]           -- cw
      | 9 => [loc 8, loc 8]           -- dw
      | 10 => [Sum.inl u, loc 7]      -- ew
      | 11 => [loc 8, loc 10]         -- fw
      | _ => [loc 9, loc 11]          -- gw (index 12)

/-- References contributed to output node `y` by gate `i`, if `y` is an output of gate `i`. -/
def gateNodeRefs (pc : PureCircuit) (y : Fin pc.n) (i : Fin pc.gates.length) :
    Option (List (Bank pc)) :=
  let loc (j : Fin 13) : Bank pc := Sum.inr (i, j)
  match pc.gates.get i with
  | .nand _ _ w =>
      if y = w then some [loc ⟨4, by omega⟩, loc ⟨4, by omega⟩] else none
  | .purify _ v w =>
      if y = v then some [loc ⟨5, by omega⟩, loc ⟨5, by omega⟩]
      else if y = w then some [loc ⟨12, by omega⟩, loc ⟨12, by omega⟩]
      else none

def nodeRefs (pc : PureCircuit) (y : Fin pc.n) : List (Bank pc) :=
  match (List.finRange pc.gates.length).findSome? (gateNodeRefs pc y) with
  | some rs => rs
  | none => []

lemma gateNodeRefs_deg {pc : PureCircuit} {y : Fin pc.n} {i : Fin pc.gates.length}
    {rs : List (Bank pc)} (h : gateNodeRefs pc y i = some rs) : rs.length ≤ 2 := by
  unfold gateNodeRefs at h
  cases hg : pc.gates.get i with
  | nand u v w =>
      simp only [hg] at h
      split at h
      · injection h with hrs; subst hrs; simp
      · cases h
  | purify u v w =>
      simp only [hg] at h
      split at h
      · injection h with hrs; subst hrs; simp
      · split at h
        · injection h with hrs; subst hrs; simp
        · cases h

lemma gateNodeRefs_not_inl {pc : PureCircuit} {y : Fin pc.n} {i : Fin pc.gates.length}
    {rs : List (Bank pc)} (h : gateNodeRefs pc y i = some rs) : Sum.inl y ∉ rs := by
  unfold gateNodeRefs at h
  cases hg : pc.gates.get i with
  | nand u v w =>
      simp only [hg] at h
      split at h
      · injection h with hrs; subst hrs; simp
      · cases h
  | purify u v w =>
      simp only [hg] at h
      split at h
      · injection h with hrs; subst hrs; simp
      · split at h
        · injection h with hrs; subst hrs; simp
        · cases h

/-- Because `pc.outputs_nodup`, at most one gate `i` yields `some` in `gateNodeRefs pc y i`. -/
lemma gateNodeRefs_unique {pc : PureCircuit} {y : Fin pc.n}
    {i j : Fin pc.gates.length} {ri rj : List (Bank pc)}
    (hi : gateNodeRefs pc y i = some ri) (hj : gateNodeRefs pc y j = some rj) :
    i = j := by
  by_contra hne
  have hy_in : ∀ (k : Fin pc.gates.length) (rk : List (Bank pc)),
      gateNodeRefs pc y k = some rk → y ∈ (pc.gates.get k).outputs := by
    intro k rk hk
    unfold gateNodeRefs at hk
    cases hg : pc.gates.get k with
    | nand u v w =>
        simp only [hg] at hk
        split at hk
        · rename_i heq; simp [Gate.outputs, heq]
        · simp at hk
    | purify u v w =>
        simp only [hg] at hk
        split at hk
        · rename_i heq; simp [Gate.outputs, heq]
        · split at hk
          · rename_i heq; simp [Gate.outputs, heq]
          · simp at hk
  have hi' := hy_in i ri hi
  have hj' := hy_in j rj hj
  have hnd := pc.outputs_nodup
  rw [List.nodup_flatMap] at hnd
  have hpair := hnd.2
  have hdisj : ∀ a b : Fin pc.gates.length, a ≠ b →
      ∀ x, x ∈ (pc.gates.get a).outputs → x ∉ (pc.gates.get b).outputs := by
    intro a b hab x hxa hxb
    have hlt : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab)
    rcases hlt with h | h
    · have := List.pairwise_iff_get.mp hpair a b h
      exact this hxa hxb
    · have := List.pairwise_iff_get.mp hpair b a h
      exact this hxb hxa
  exact hdisj i j hne y hi' hj'

lemma nodeRefs_of_gate {pc : PureCircuit} {y : Fin pc.n}
    {i : Fin pc.gates.length} {rs : List (Bank pc)}
    (hi : gateNodeRefs pc y i = some rs) : nodeRefs pc y = rs := by
  unfold nodeRefs
  cases hf : (List.finRange pc.gates.length).findSome? (gateNodeRefs pc y) with
  | none =>
      have := List.findSome?_eq_none_iff.mp hf i (List.mem_finRange i)
      simp [hi] at this
  | some rs' =>
      obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some hf
      have hij : i = j := gateNodeRefs_unique hi hj
      subst hij
      rw [hi] at hj
      exact Option.some.inj hj.symm

def reduceNet (pc : PureCircuit) : R2Net (Bank pc) where
  refs
    | Sum.inl y => nodeRefs pc y
    | Sum.inr (i, k) => internalRefs pc i k
  deg_le_two
    | Sum.inl y => by
        dsimp only []
        unfold nodeRefs
        cases hf : (List.finRange pc.gates.length).findSome? (gateNodeRefs pc y) with
        | none => simp
        | some rs =>
            obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hf
            exact gateNodeRefs_deg hi
    | Sum.inr (i, k) => by
        dsimp only []
        unfold internalRefs
        cases pc.gates.get i <;> fin_cases k <;> simp
  no_self
    | Sum.inl y => by
        dsimp only []
        unfold nodeRefs
        cases hf : (List.finRange pc.gates.length).findSome? (gateNodeRefs pc y) with
        | none => simp
        | some rs =>
            obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hf
            exact gateNodeRefs_not_inl hi
    | Sum.inr (i, k) => by
        dsimp only []
        unfold internalRefs
        cases pc.gates.get i <;> fin_cases k <;> simp

/-- **Whole-reduction soundness theorem:** for every Pure-Circuit instance `pc`,
    every `(D)-(1/9)` vector of `reduceNet pc` decodes to a valid Pure-Circuit assignment. -/
theorem reduction_sound (pc : PureCircuit) (x : Bank pc → ℚ)
    (hx : IsDE (1 / 9) (reduceNet pc) x) :
    pc.Valid (fun y => decode (1 / 9) (x (Sum.inl y))) := by
  intro g hg
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
  have hdist : g.distinct := pc.gate_distinct g hg
  cases g with
  | nand u v w =>
      have hw_refs : nodeRefs pc w = [Sum.inr (i, ⟨4, by omega⟩), Sum.inr (i, ⟨4, by omega⟩)] :=
        nodeRefs_of_gate (i := i) (by unfold gateNodeRefs; rw [hi]; simp)
      have h0 : BankOK (1 / 9) (x (Sum.inl u) + x (Sum.inl v)) (x (Sum.inr (i, ⟨0, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨0, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simpa using this
      have h1 : BankOK (1 / 9) (2 * x (Sum.inr (i, ⟨0, by omega⟩))) (x (Sum.inr (i, ⟨1, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨1, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      have h2 : BankOK (1 / 9) (x (Sum.inr (i, ⟨0, by omega⟩))) (x (Sum.inr (i, ⟨2, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨2, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simpa using this
      have h3 : BankOK (1 / 9) (x (Sum.inr (i, ⟨1, by omega⟩)) + x (Sum.inr (i, ⟨2, by omega⟩))) (x (Sum.inr (i, ⟨3, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨3, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simpa using this
      have h4 : BankOK (1 / 9) (2 * x (Sum.inr (i, ⟨3, by omega⟩))) (x (Sum.inr (i, ⟨4, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨4, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      have hw : BankOK (1 / 9) (2 * x (Sum.inr (i, ⟨4, by omega⟩))) (x (Sum.inl w)) := by
        have := hx (Sum.inl w)
        simp only [reduceNet, hw_refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      have hR : RestorerOK (1 / 9) (x (Sum.inr (i, ⟨0, by omega⟩)))
          (x (Sum.inr (i, ⟨1, by omega⟩))) (x (Sum.inr (i, ⟨2, by omega⟩)))
          (x (Sum.inr (i, ⟨3, by omega⟩))) (x (Sum.inr (i, ⟨4, by omega⟩)))
          (x (Sum.inl w)) := ⟨h1, h2, h3, h4, hw⟩
      have hu0 : 0 ≤ x (Sum.inl u) := (hx (Sum.inl u)).1
      have hv0 : 0 ≤ x (Sum.inl v) := (hx (Sum.inl v)).1
      have hns := nand_spec (by norm_num) (by norm_num) hu0 hv0 h0 hR
      constructor
      · intro hor
        exact decode_one (hns.2 (hor.imp decode_eq_zero_mp decode_eq_zero_mp))
      · rintro ⟨hu, hv⟩
        exact decode_zero (by norm_num) (hns.1 ⟨decode_eq_one_mp hu, decode_eq_one_mp hv⟩)
  | purify u v w =>
      have hv_ne_w : v ≠ w := hdist.2.2
      have hv_refs : nodeRefs pc v = [Sum.inr (i, ⟨5, by omega⟩), Sum.inr (i, ⟨5, by omega⟩)] :=
        nodeRefs_of_gate (i := i) (by unfold gateNodeRefs; rw [hi]; simp)
      have hw_refs : nodeRefs pc w = [Sum.inr (i, ⟨12, by omega⟩), Sum.inr (i, ⟨12, by omega⟩)] :=
        nodeRefs_of_gate (i := i) (by unfold gateNodeRefs; rw [hi]; simp [Ne.symm hv_ne_w])
      -- v-arm
      have ha_v : BankOK (1 / 9) (2 * x (Sum.inl u)) (x (Sum.inr (i, ⟨0, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨0, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      have hb_v : BankOK (1 / 9) (x (Sum.inr (i, ⟨0, by omega⟩))) (x (Sum.inr (i, ⟨1, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨1, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simpa using this
      have hc_v : BankOK (1 / 9) (2 * x (Sum.inr (i, ⟨1, by omega⟩))) (x (Sum.inr (i, ⟨2, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨2, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      have hd_v : BankOK (1 / 9) (x (Sum.inl u) + x (Sum.inr (i, ⟨1, by omega⟩))) (x (Sum.inr (i, ⟨3, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨3, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simpa using this
      have he_v : BankOK (1 / 9) (x (Sum.inr (i, ⟨2, by omega⟩)) + x (Sum.inr (i, ⟨3, by omega⟩))) (x (Sum.inr (i, ⟨4, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨4, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simpa using this
      have hf_v : BankOK (1 / 9) (2 * x (Sum.inr (i, ⟨4, by omega⟩))) (x (Sum.inr (i, ⟨5, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨5, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      have hv_ok : BankOK (1 / 9) (2 * x (Sum.inr (i, ⟨5, by omega⟩))) (x (Sum.inl v)) := by
        have := hx (Sum.inl v)
        simp only [reduceNet, hv_refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      -- w-arm
      have ha_w : BankOK (1 / 9) (x (Sum.inl u)) (x (Sum.inr (i, ⟨6, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨6, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simpa using this
      have hb_w : BankOK (1 / 9) (2 * x (Sum.inr (i, ⟨6, by omega⟩))) (x (Sum.inr (i, ⟨7, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨7, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      have hc_w : BankOK (1 / 9) (2 * x (Sum.inr (i, ⟨7, by omega⟩))) (x (Sum.inr (i, ⟨8, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨8, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      have hd_w : BankOK (1 / 9) (2 * x (Sum.inr (i, ⟨8, by omega⟩))) (x (Sum.inr (i, ⟨9, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨9, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      have he_w : BankOK (1 / 9) (x (Sum.inl u) + x (Sum.inr (i, ⟨7, by omega⟩))) (x (Sum.inr (i, ⟨10, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨10, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simpa using this
      have hf_w : BankOK (1 / 9) (x (Sum.inr (i, ⟨8, by omega⟩)) + x (Sum.inr (i, ⟨10, by omega⟩))) (x (Sum.inr (i, ⟨11, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨11, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simpa using this
      have hg_w : BankOK (1 / 9) (x (Sum.inr (i, ⟨9, by omega⟩)) + x (Sum.inr (i, ⟨11, by omega⟩))) (x (Sum.inr (i, ⟨12, by omega⟩))) := by
        have := hx (Sum.inr (i, ⟨12, by omega⟩))
        dsimp only [reduceNet] at this; unfold internalRefs at this; rw [hi] at this
        simpa using this
      have hw_ok : BankOK (1 / 9) (2 * x (Sum.inr (i, ⟨12, by omega⟩))) (x (Sum.inl w)) := by
        have := hx (Sum.inl w)
        simp only [reduceNet, hw_refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
        rwa [← two_mul] at this
      have hpv := purify_v_arm_e19_full ha_v hb_v hc_v hd_v he_v hf_v hv_ok
      have hpw := purify_w_arm_e19_full ha_w hb_w hc_w hd_w he_w hf_w hg_w hw_ok
      refine ⟨?_, ?_, ?_⟩
      · intro hu
        have hu' : 8 / 9 ≤ x (Sum.inl u) := by linarith [decode_eq_zero_mp hu]
        exact ⟨decode_zero (by norm_num) (by linarith [hpv.2 (by linarith)]),
               decode_zero (by norm_num) (by linarith [hpw.1 hu'])⟩
      · intro hu
        have hu' : x (Sum.inl u) = 0 := decode_eq_one_mp hu
        exact ⟨decode_one (hpv.1 hu'), decode_one (hpw.2 (by linarith))⟩
      · by_cases hth : 7 / 18 ≤ x (Sum.inl u)
        · left
          exact decode_zero (by norm_num) (by linarith [hpv.2 hth])
        · right
          push Not at hth
          exact decode_one (hpw.2 (le_of_lt hth))

/-! ### 5. Concrete Pure-Circuit instance satisfying all hypotheses -/

/-- A concrete 3-node Pure-Circuit instance consisting of a single `PURIFY(0; 1, 2)` gate. -/
def concretePC : PureCircuit where
  n := 3
  gates := [.purify 0 1 2]
  gate_distinct := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨by decide, by decide, by decide⟩
  outputs_nodup := by decide

/-- Explicit rational `(D)-(1/9)` clearing vector on `reduceNet concretePC`
    with input `x_0 = 1` (bit `0`), verifying all hypotheses of `reduction_sound`. -/
def concreteX : Bank concretePC → ℚ
  | Sum.inl _ => 1
  | Sum.inr (_, k) =>
      match k.val with
      | 1 | 4 | 7 | 9 | 11 => 1
      | _ => 0

theorem concrete_isDE : IsDE (1 / 9) (reduceNet concretePC) concreteX := by
  intro b
  cases b with
  | inl y =>
      fin_cases y
      · dsimp only [reduceNet]
        have h : nodeRefs concretePC ⟨0, by decide⟩ = [] := by
          unfold nodeRefs; decide
        rw [h]; simp [concreteX, BankOK]; norm_num
      · dsimp only [reduceNet]
        have h : nodeRefs concretePC ⟨1, by decide⟩ = [Sum.inr (⟨0, by decide⟩, ⟨5, by decide⟩), Sum.inr (⟨0, by decide⟩, ⟨5, by decide⟩)] :=
          nodeRefs_of_gate (i := ⟨0, by decide⟩) (by decide)
        rw [h]; simp [concreteX, BankOK]; norm_num
      · dsimp only [reduceNet]
        have h : nodeRefs concretePC ⟨2, by decide⟩ = [Sum.inr (⟨0, by decide⟩, ⟨12, by decide⟩), Sum.inr (⟨0, by decide⟩, ⟨12, by decide⟩)] :=
          nodeRefs_of_gate (i := ⟨0, by decide⟩) (by decide)
        rw [h]; simp [concreteX, BankOK]; norm_num
  | inr p =>
      rcases p with ⟨i, k⟩
      fin_cases i
      have hi : concretePC.gates.get ⟨0, by decide⟩ = .purify ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ := rfl
      fin_cases k <;>
        (dsimp only [reduceNet]; unfold internalRefs; rw [hi];
         simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, concreteX, BankOK];
         norm_num)

theorem concrete_valid :
    concretePC.Valid (fun y => decode (1 / 9) (concreteX (Sum.inl y))) :=
  reduction_sound concretePC concreteX concrete_isDE

#print axioms restorer_zero_exact
#print axioms restorer_one_exact
#print axioms nand_spec
#print axioms not_spec_le_e19
#print axioms copy_spec
#print axioms purify_v_arm_e19_full
#print axioms purify_w_arm_e19_full
#print axioms reduction_sound
#print axioms concrete_isDE
#print axioms concrete_valid
