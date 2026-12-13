# Four successive offsets in the σ(n) − 1 problem

Write $x_i=a_i q_i^2$. When $a_i$ and $q_i$ are distinct primes, a row of the divisor-sum iteration reads

$$a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1).$$

The following estimates require only the four equations for $0\le i<4$, with natural numbers $a_i,q_i$, the five $q_i$ odd, and $R\ge 1$ bounding the four absolute differences $|q_{i+1}-q_i|$.

- [Window.dichotomy](SigmaOffsetAll.lean#L690) gives $q_0\le(6R)^{15}$ or $q_0^4\le128000R^{12}(a_0+q_0)$.
- [Window.gap](SigmaOffsetAll.lean#L707) gives $q_0\le(6R)^{15}$ whenever $a_0\le q_0^3$. No bound on the subsequent $a_i$ is needed.
- In the quintic boxes of [R2.H2.R3](https://github.com/lefttosolve2/open-math-agents/pull/265550), [quintic_box](SigmaOffsetAll.lean#L748) shows that if $(6R)^{15}\le N$, some consecutive $q$ values in every four transitions differ by more than $R$. The proof uses $q_0>N$ and $a_0q_0^2\le N^5$. It leaves open whether a sublinear list of pairs of offsets suffices and whether every orbit terminates.

## Why a cubic appears

Let $\Phi(X)=X^2+X+1$, $w_i=a_i+q_i$, $h=q_{i+1}-q_i$ and $Y=X+h$. Then

$$w_{i+1}Y^2=\Phi(X)w_i+Y^3-X^3\qquad (X=q_i).$$

Inverting $\Phi(Y-h)$ modulo $Y^2$ after clearing $\Phi(-h)^2$ gives a linear remainder. Apply this to [two consecutive rows](SigmaOffsetAll.lean#L284). With shifts $h,k$ the result is

$$m w_0=U_0(q_0)+l q_1^2 q_2^2,\qquad
 m=\Phi(-h)^2\Phi(-k)^2\Phi(-h-k)^2,$$

where $l$ is an integer and $U_0$ is an integer cubic of degree at most three. Each coefficient of $X^j$ is bounded by $50000R^{13-j}$. If both alternatives fail, [the last term vanishes](SigmaOffsetAll.lean#L575). The same multiplier then works at subsequent rows. Divide $\Phi(X)U_i(X)+m(Y^3-X^3)$ by $Y^2$ in the shifted variable. The remainder has degree at most one and its coefficients are [strictly smaller](SigmaOffsetAll.lean#L494) in absolute value than $q_{i+1}$. Divisibility at the actual point first kills the constant term, then the linear term. This gives the polynomial identity for the next cubic.

## Descent at two

The first three identities imply homogeneous relations between the coefficients of $U_0,\ldots,U_3$ by eliminating the multiplier. The fourth identity gives one more homogeneous relation from the double root at $X=-h$. For $U_i(X)=A_iX^3+B_iX^2+C_iX+D_i$, [reduction modulo two](SigmaOffsetAll.lean#L107) uses the even shifts to give

$$C_i=D_i=0,\quad A_{i+1}=A_i,\quad B_{i+1}=A_i+B_i,\quad C_{i+1}=A_i+B_i+C_i$$

for $i=0,1,2$ in the field with two elements. The last equation at the double root gives $D_3=0$. Therefore all four coefficient vectors vanish modulo two. Halving all four at once preserves the homogeneous relations. [Descent](SigmaOffsetAll.lean#L156) forces $U_0(q_0)=0$, contradicting $m w_0>0$.

## Verification

The integrated file imports Mathlib alone. Use either [Mathlib for Lean 4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) or [Mathlib for Lean 4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

```sh
python3 check.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/mathlib4
```

When using Mathlib as a Lake dependency, add `--packages /path/to/project/.lake/packages`. The script compiles in an empty directory with warnings as errors, compares [36 axiom reports](axioms.txt), then runs leanchecker. The [4.33.1](check-4.33.1.log) and [4.34.1](check-4.34.1.log) logs identify the exact source and toolchains.
