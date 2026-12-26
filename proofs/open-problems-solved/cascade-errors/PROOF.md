# Proof

λ = a/(a+b), μ = b/(a+b), I = -log(2√(λμ)) > 0, ℓ = log(λ/μ), P = p_1 + ... + p_t.

**Upper bound.** Let the first k players reveal and nobody after them. Let A_n = Σ_h √(W_1(h) W_2(h)) over the histories of n actions, W_θ the probability in state θ. An open signal multiplies A by exactly 2√(λμ), any other step does not raise it (Cauchy-Schwarz). A Bayesian errs with probability at most √(λμ) A_n. So the errors are at most μk + t(2√(λμ))^k, and k = ⌈log t / I⌉ gives (μ/I) log t + 2.

**Lower bound, every policy.** Let x be the log likelihood ratio in favour of the wrong state. For x > ℓ every Bayesian errs (wrong cascade); at x = ℓ a tie is broken by the own signal, so x = ℓ is no cascade. Two wrong first signals lead to x = 2ℓ, with probability μ². In a wrong cascade x falls by ℓ with probability pλ and rises by u(p) = log((1-pμ)/(1-pλ)) otherwise.

1. For every slope s ≥ 0: pλ e^{-sℓ} + (1-pλ) e^{s u(p)} ≥ e^{-Ip}. For s ≤ 1, concavity of z^s gives (1-pλ)e^{su} ≥ (1-p) + pμ e^{sℓ}; then λe^{-sℓ} + μe^{sℓ} ≥ 2√(λμ), and 1-p+2p√(λμ) ≥ (2√(λμ))^p. For s ≥ 1 the sum is at least 1 (relative entropy is not negative). For s ≥ λ/(λ-μ) the second term alone is at least 1 (Bernoulli).
2. For small κ > 0 put w = λ/((λ-μ)κ), and V(x) = 0 for x ≤ ℓ, V(x) = exp(-(κ/2) max(2ℓ + w - x, 0)²) for x > ℓ. The slope of log V goes slowly from 0 at the top to a steep one at the edge. By 1, one step keeps the mean of V at least e^{-(I+Cκ)p} times what it was, with C depending on a, b only.
3. So a wrong cascade holds at player n+1 with probability at least c(κ) e^{-(I+Cκ)P}, n ≥ 2, in either state.
4. Revealers err with probability μ. Hence errors ≥ μP - 2μ + c(κ) e^{-(I+Cκ)P} (t - 2 - P). If (I+Cκ)P ≥ (1-κ) log t, the first term is at least μ(1-κ)/(I+Cκ) log t (up to a constant). If not, the last term is of order t^κ or more, which is above any multiple of log t. Let κ go to 0.

**0 < c < κ⋆.** With r = a/b and y = (r-1)/log r, 1/κ⋆ = 1 + y log y - y. It is positive since y > 1. Put s = log y / log r, in [0,1]. Bernoulli gives r^{1-s} ≤ 1 + (1-s)(r-1), that is y log y ≤ r - r/y, so 1/κ⋆ ≤ 1 + r - (y + r/y) ≤ 1 + r - 2√r = (1 - 2√(λμ))/μ < I/μ = 1/c.
