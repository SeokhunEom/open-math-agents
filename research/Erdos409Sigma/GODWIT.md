# Growth below the seventh power

Under the same unitary divisor hypothesis as in [the sixth-power result](GUILLEMOT.md), [SigmaCrag.seventh](SigmaCragAll.lean#L1109) proves that if no $x_j$ is squarefree, then for every positive integer $d$,

$$x_j^d > j^{7d-1} \quad\text{eventually}.$$

Thus [R2.H2 is equivalent](SigmaCragAll.lean#L1136) to showing that each allowed orbit has a positive integer $d$ for which $x_j^d\le j^{7d-1}$ infinitely often. This also removes the need for the extra alternative in the [three-prime reduction](WHIMBREL.md).

## What changes in this proof

At a transition $a(qr)^2$, write $A,Q,R$ for the respective logarithmic sizes relative to the scale. A fixed power saving below seven gives $A+2(Q+R)<7$, so the smaller of $Q,R$ is below $3/2$.

* The [polynomial representation theorem](SigmaShoalFlowAll.lean#L101) reaches the full open range below $3/2$. It controls derivatives at consecutive translates, paying for overlaps using the logarithm of a factorial.
* The [local argument](SigmaCragAll.lean#L234) treats the order at the linear prime separately. The [height estimate](SigmaCragAll.lean#L732) saves one logarithmic unit for a generating pair whose values encode a broad input.
* The resulting [uniform implication](SigmaCragAll.lean#L1078) rules out a return below any fixed exponent of the indicated form. No eventual polynomial upper bound on the orbit is used.

This is a necessary growth condition for a counterexample. It leaves open the existence of an orbit that grows at least this fast.

## Reproduction

Using the [pinned dependencies](README.md#reproduction), run

~~~sh
python3 -u check_godwit.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~

The [independent run](checks/godwit.log) rebuilt and replayed 916 OpenAI Math modules and all 2,635 selected applications with Lean 4.34.1. It checked 94 new axiom reports in the 12 added modules.
