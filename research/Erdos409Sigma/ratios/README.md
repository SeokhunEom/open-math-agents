# Two consecutive rational affine relations in the σ(n) − 1 problem

Write $x_i=a_i q_i^2$. Assume the two equations

$$a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1),\qquad i=0,1.$$

Take natural numbers with each $q_i>0$, with $a_1$ and $q_1$ odd and $3\nmid q_1$. For each of the two edges, suppose there are integers $u,v,b$ such that

$$v q_i-u=b q_{i+1},\qquad |u|\le B,\qquad 1\le v,b\le B.$$

The triples may differ. A large difference between adjacent bases is allowed. For example, $q_{i+1}=4q_i-3$ has $B=4$ regardless of the size of the difference.

- [height](SigmaRatioAll.lean#L554) gives $q_0\le 4608 B^{11}$ or $q_0^2\le 96 B^6(a_0+1)$.
- In the quintic boxes in [R2.H2.R3](https://github.com/lefttosolve2/open-math-agents/pull/265550), [quintic_box](SigmaRatioAll.lean#L596) gives $q_0^4\le192 B^6 N^5$ provided $4608 B^{11}\le N$. Thus if $q_0^4>192 B^6 N^5$, at least one of the two affine relations requires larger coefficients.

The earlier [four-step estimate](../offsets/README.md) covers small additive shifts for the entire quintic box. The two-step estimate permits rational slopes and restricts the upper range of $q_0$. The case of two unrestricted slopes and the hitting set in H2 remain open.

## How the two equations interact

For a row $(x,y,p,q)=(q_i,q_{i+1},a_i,a_{i+1})$, put $M=vx-u=by$, $D=u^2+uv+v^2$, $A=2u+v$. Then $v^2(x^2+x+1)=D+AM+M^2$. Multiplying by $D-AM$ and using the row gives

$$y^2\mid D^2(p+1)-v^2(D-AM).$$

If both alternatives in [height](SigmaRatioAll.lean#L554) fail, the [absolute value](SigmaRatioAll.lean#L455) of the right side is smaller than $y^2$ in the first row. It vanishes. Substitution now gives two exact identities

$$D^2(p+1)=v^2(D-AM),\qquad D^2(q+1)=D^2+b^2(D-A^2)-A b^3 y.$$

The second identity bounds $q+1$ by $24B^4 y$, so the same vanishing argument applies to the next row.

Let the second triple be $(t,s,c)$, with $E=t^2+ts+s^2$ and $F=2t+s$. The two expressions for $q+1$ are affine in $y$. After clearing denominators, their constant terms differ by a multiple of $y$ of absolute value at most $243B^8<y$. Thus [the slopes coincide](SigmaRatioAll.lean#L498) and $E^2 A b^3=D^2 F s^3$.

A primitive first pair has $D\mid AM$, hence $D\mid 3M$ by $A^2+3v^2=4D$. This yields $D^2\mid 3AM^3$ for all pairs by homogeneity. Equality of slopes then gives $E^2\mid 3F(sy)^3$. After removing a common factor from $(t,s)$, its own first identity gives $E\mid F(sy-t)$. Together they imply [the primitive norm divides 27](SigmaRatioAll.lean#L73). A primitive norm is never divisible by 9. The remaining cases $E=1,3$ contradict positivity, oddness or $3\nmid y$ by [finite elimination](SigmaRatioAll.lean#L135).

## Verification

The integrated file imports Mathlib alone. Use either [Mathlib for Lean 4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) or [Mathlib for Lean 4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

```sh
python3 check.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/mathlib4
```

When using Mathlib as a Lake dependency, add `--packages /path/to/project/.lake/packages`. The script compiles in an empty directory with warnings as errors, compares [32 axiom reports](axioms.txt), then runs leanchecker. The [4.33.1](check-4.33.1.log) and [4.34.1](check-4.34.1.log) logs identify the exact source and toolchains.
