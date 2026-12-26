# Proof

Notation. Γ = sum of all slopes. For a trader, λ = 1/(Γ - own slope) is the price impact, T the precision of v given own signal and residual supply, r = B/W where the residual supply shows B·v plus noise of variance W (informed: B = sum of the others' β; uninformed: B = sum of all β). u = λT, g = Γλ, D = u + r + ρ.

## Step 0: best response
The certainty equivalent is quadratic in the quantity x, with x² coefficient -(λ + ρ/(2T)). A maximiser for every signal and residual supply gives 2λ + ρ/T >= 0 and the first-order condition as an identity in (i, s). Comparing coefficients:
- informed: g·τe = (2u+ρ)β, g·D = 2u+ρ, and 2u+ρ > 0 (because τe·g is not 0). Hence β·D = τe.
- uninformed: g·D = 2u+ρ >= 0.
- intercepts: μ·D = -r·(sum of the other intercepts).

## Step 1: every β is positive (the second-order condition is what does it)
β is never 0. Suppose some β < 0; then that trader has D < 0 and g < 0.
- Γ < 0: the trader has λ > 0, u > 0. Take the negative β smallest in size. D < 0 gives β·B > τe·W = (sum of the others' β²) + τe·σz. But β·B = sum of β·β_k <= sum of β_k², term by term (negative β_k are at least as large in size; positive ones give a negative product). Contradiction.
- Γ > 0: that trader has λ < 0, u < 0, so r < -ρ/2 and B < 0, so the sum of all β is negative. Then r < 0 for every trader. From g·D = 2u+ρ >= 0 every slope (g-1)/λ is positive. So Γ - own slope > 0 for everyone, so λ > 0, against λ < 0.

## Step 2: Γ > 0 and every λ > 0
β > 0 gives r >= 0. If Γ < 0 then D > 0, g > 0, λ < 0, u < 0 and every slope (g-1)/λ = (u-r)/(Dλ) is positive, so Γ > 0. Contradiction. So Γ > 0, and g > 0, λ > 0.

## Step 3: informed traders
From Γ u D = T(2u+ρ) and D = τe/β:  Γ τe = β T (2 + ρ/u).
Take β_a > β_b. The other informed have total C >= 0 and sum of squares Q; σ² = 1/τe; K = σ²Q + σz. Then
- β r is non-decreasing: β_a(C+β_b)/(K+σ²β_b²) >= β_b(C+β_a)/(K+σ²β_a²);
- β T is strictly increasing: the difference is (β_a-β_b) times
  (τv+τe)W_aW_b + K(C² - β_aβ_b) + σ²(C²(β_a²+β_aβ_b+β_b²) + 2Cβ_aβ_b(β_a+β_b) + β_a²β_b²), over W_aW_b,
  which is positive because (τv+τe)σ² >= 1.
β u = τe - β r - βρ, so β_a u_a <= β_b u_b (strictly if ρ = 0 by the strict form of the first point), so u_a < u_b. Then the right side of Γτe = βT(2+ρ/u) is larger for a than for b. Contradiction. So all informed β are equal, hence B, W, T, λ and the slope.

## Step 4: uninformed traders
All share T and r, and u solves Γu(u+r+ρ) = T(2u+ρ). Two different positive roots u1, u2 would give Γu1u2 + Tρ = 0 (and for ρ = 0 the root is single), impossible. So λ and the slope are the same.

## Step 5: intercepts
μ(u+ρ) = -r·S, S the sum of all intercepts. So each intercept is -a·S with a >= 0, hence (1 + sum a)S = 0, S = 0, all intercepts zero.
