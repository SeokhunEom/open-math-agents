# Finite algebraic capture at the ninth-power cutoff

The [previous estimate](GODWIT.md) rules out returns below every fixed power less than seven. This part treats a larger range by studying a different obstruction.

Consider a [sample of long intervals](SigmaHarbourSample.lean#L19) of a strictly growing allowed orbit. Every term on an interval has prime factors larger than the scale $M$ and is at most $M^9$. A starting position is picked from a band of width $M$ with the fullness and distinctness assumptions in the definition. We work at offsets smaller than every fixed positive power of $M$.

[SigmaCairn.excluded](SigmaCairnExcluded.lean) proves that no finite set of generators over the table constants has the following properties after taking algebraic closure in the ambient ultrafield.

1. The field contains the starting value.
2. Whenever it contains the current value at such an offset, it contains every divisor of the current value and the next value.

## Main steps

* A [perturbation argument](SigmaRidgeAll.lean#L373) bounds the number of connected components of the zero set of a nonnegative polynomial of degree at most six in $m$ real variables by $7^m$. Cubic relations on the observation space can thus be equipped with a [common real sign choice](SigmaCairnAll.lean#L243) from a short list.
* With that sign choice, [a valid record of factor pairs](SigmaShalePrediction.lean#L129) predicts the next value and the full divisor list through a long interval. The construction allows three square factors.
* [Two occurrences of the same record](SigmaHarbourEgret.lean#L156) then give a linear recurrence for those divisor lists. The [recurrence obstruction](SigmaHarbourIbis.lean#L161) rules this out.

This result is about a field closed under forward steps. A bound on an orbit alone does not assert the existence of such a field.

## Reproduction

Using the [pinned dependencies](README.md#reproduction), run

~~~sh
python3 -u check_razorbill.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~

The [independent run](checks/razorbill.log) rebuilt and replayed 916 OpenAI Math modules and all 2,659 selected applications with Lean 4.34.1. It checked 261 new axiom reports in the 24 added modules.
