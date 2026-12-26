# A uniform time bound from the joint radical inequality

[Theorem SigmaLinnet.uniform](SigmaLinnetAll.lean#L260) discharges the arithmetic hypothesis of [the quadratic chain model](PARULA.md). For a nonzero rational polynomial $P$ there is a constant $M$ such that $P(x)=0$ and $\mathrm{Window}(x,n)$ imply $n\le M$, simultaneously for all characteristic-zero fields. Proving termination of the divisor-sum iteration still requires other steps.

## Squares in a geometric progression

[Theorem SigmaLinnet.powers](SigmaLinnetAll.lean#L237) proves that for fixed nonzero $a,b$ in a number field $K$ only finitely many nonnegative integers $t$ satisfy
$$
1-a4^t=by^2 \quad \text{for some }y\in K.
$$

Write $z=a4^t$. Use the [OpenAI Math joint radical inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L27) with one coordinate and $\eta=1/4$. The exceptional polynomial and $z=1$ account for [finitely many exponents](SigmaLinnetAll.lean#L164) by injectivity. In the remaining cases
$$
\tfrac34 h(z)\le \operatorname{rad}(z,1-z)+O_K(1).
$$
Outside the finite places supporting $a,b,4$, the number $z$ is a unit. A nonzero radical charge there means $|1-z|_v<1$, whence $|y|_v<1$. The [local charge](SigmaLinnetAll.lean#L33) is at most $\log\max(1,|y^{-1}|_v)$. Infinite places have zero charge. Taking the normalized mean gives
$$
\operatorname{rad}(z,1-z)\le h(y)+O_{K,a,b}(1)
   \le \tfrac12 h(z)+O_{K,a,b}(1).
$$
Thus the [height of $z$ is bounded](SigmaLinnetAll.lean#L133). Since $t h(4)\le h(z)+h(a)$ and $h(4)>0$, this bounds $t$.

## Reproduction

Use the [pinned Lean, Mathlib and OpenAI Math versions](README.md) and run in this directory.

~~~sh
python3 -u check_linnet.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~

The [replay log](checks/linnet.log) records 916 OpenAI Math modules, both application files and 138 axiom reports. The checker starts with an empty output directory. The unconditional result uses Lean 4.34.1. The [Mathlib-only part](PARULA.md) also passes on 4.33.1.
