# Proof of Part 2 of `cvitanic-prelec-radas-sikic-end-characterization`

We answer **in the negative** the second open question in Section 7 (p. 19) and Remark 6.2 (p. 18) of Cvitanić, Prelec, Radas, and Šikić (`arXiv:2611.38434v1`):

> **Theorem (`no_full_domain_implementation_example_6_1`).**
> There is **no** real-valued IC mechanism $(f_{11}, f_{10}, f_{01}, f_{00})$ on the full domain $D_+ = \{(x, y) \in (0, 1)^2 : y < x\}$ (with report space $\{0, 1\} \times (0, 1)$, assuming **no** continuity, smoothness, or boundedness) whose truthful interim payoffs equal the information-gain payoffs of Example 6.1:
> $$V_1(x, y) = x \log\frac{x}{y} + \log(1 - x + y), \qquad V_0(x, y) = (1 - y) \log\frac{1 - y}{1 - x} + \log(1 - x + y).$$

## Proof (3 short steps)

1. **Pointwise necessary inequality on $D_+$ (`prop_6_5_alpha_bound`, Proposition 6.5 without $\epsilon$).**
   Suppose $(f_{11}, f_{10}, f_{01}, f_{00})$ is IC on $D_+$ and implements $(V_1, V_0)$. For any $(x, y) \in D_+$:
   - Honest type-1 payoff: $V_1(x, y) = x f_{11}(x, x) + (1 - x) f_{10}(x, y)$.
   - Type-0 IC against deviating to $(1, x)$: $V_0(x, y) \ge y f_{11}(x, x) + (1 - y) f_{10}(x, y)$.
   Multiply the first equality by $(1 - y) > 0$, subtract $(1 - x) > 0$ times the second inequality to eliminate $f_{10}(x, y)$:
   $$(1 - y) V_1(x, y) - (1 - x) V_0(x, y) \le (x - y) f_{11}(x, x).$$

2. **Explicit blow-up at $x = 1/2$ as $y \to 0^+$ (`example_6_1_alpha_unbounded_at_half`).**
   Let $A := f_{11}(1/2, 1/2) \in \mathbb{R}$, set $c := 4 \max(0, A) + 8 \ge 8$, and set $y := \frac{1}{2} e^{-c}$.
   Then $0 < y < \frac{1}{2}$, so $(\frac{1}{2}, y) \in D_+$. Using $\log 2 < 1$ (since $2 < e$):
   - $\log\big(\frac{1}{2y}\big) = \log(e^c) = c$, and $\log(\frac{1}{2} + y) \ge \log\frac{1}{2} = -\log 2 > -1$.
     Hence $V_1(\frac{1}{2}, y) = \frac{c}{2} + \log(\frac{1}{2} + y) \ge \frac{c}{2} - 1 \ge 0$.
   - Since $1 - y \ge \frac{1}{2}$ and $V_1(\frac{1}{2}, y) \ge 0$, we have $(1 - y) V_1(\frac{1}{2}, y) \ge \frac{c}{4} - \frac{1}{2}$.
   - Since $1 - y < 1$, we have $2(1 - y) < 2$ and $\frac{1}{2} + y < 1$, so $V_0(\frac{1}{2}, y) = (1 - y) \log(2(1 - y)) + \log(\frac{1}{2} + y) \le 1 \cdot \log 2 + 0 < 1$.
   - Hence $(1 - y) V_1(\frac{1}{2}, y) - \frac{1}{2} V_0(\frac{1}{2}, y) \ge \frac{c}{4} - 1 = \max(0, A) + 1$.
   - Meanwhile, since $0 < \frac{1}{2} - y < \frac{1}{2}$, we have $(\frac{1}{2} - y) A \le \frac{1}{2} \max(0, A) < \max(0, A) + 1$.

3. **Contradiction (`no_full_domain_implementation_example_6_1`).**
   Steps 1 and 2 yield $(\frac{1}{2} - y) A < (\frac{1}{2} - y) A$, impossible.

*(Remark: The same argument holds for any positive constant multiple of $\log$, e.g., base-2 $\log_2$.)*

## Note on Part 1

The first open question (*"Whether one mechanism can deliver the prescribed payments and also protect honesty against more profitable equilibria"*) is NOT addressed here and remains open.
