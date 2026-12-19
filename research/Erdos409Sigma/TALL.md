# Prime transitions at an arbitrary fixed power

[**SigmaTall.Series.closed**](SigmaTallPropagation.lean) extends the [six-generator argument](TRIANGULAR.md) to each fixed exponent $D$. Use its same field, list and broadness hypotheses. At a sample level $V$ let $M=L(V)$, with $M \le V \le M^2$ and $M\ge \max(256,3D+1)$. Require a broad starting value $0<r\le M^D$. At every marked index let $x,a,y$ be primes, $x\ne a$, $M<x,y$, $a x^2\le M^D$ and
$$
b y^2 = (a+1)(x^2+x+1)-1, \qquad b>0.
$$

There is a set of at most $D+1$ generators drawn from $r$ and the marked $x$ values. In the relative algebraic closure of the field they generate over the table constants, the starting value belongs to the field and so does every marked triple $x,a,by^2$ whose input $ax^2$ belongs to the field.

## Proof

At a critical prime, the two positive integer invariants of the transition can have valuation at most $3D$. Indeed, [both are bounded](SigmaTallOrders.lean) by $228 M^{3D}< y^{3D+1}$. The integers from $1$ to $3D$ are units at $y$. This gives a [finite family of local charts](SigmaTallPrice.lean) for any fixed $D$, with the same gain of at least $\log M$ per independent prime. The [determinant evaluation](SigmaTallDeterminant.lean) uses the order of independent choices, keeping each earlier state fixed.

The starting value costs at most $D\log M$ per copy. Picking $D+1$ fresh independent roots in succession would leave at least $\log M$ per copy. The [balance inequality](SigmaTallBalance.lean) absorbs the cost of a shared parameter tuple after sufficiently many repetitions. The global upper bound then gives a [contradiction](SigmaTallBudget.lean). [Independent copies](SigmaTallIndependent.lean) and [greedy choice](SigmaTallGreedy.lean) supply the generators.

## Reproduction

Use the [replay instructions](README.md#reproduction) with the extra argument `--target SigmaTallPropagation`. The dependency set has 391 application modules and 916 OpenAI Math modules. See the [verification record](checks/tall.log). This is a supplementary proof. Termination and R2.H2 remain open.
