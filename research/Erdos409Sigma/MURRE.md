# Three recurring factor patterns near exponent seven

Let x be a strictly increasing allowed orbit of the map n ↦ σ(n) − 1. Assume that for every positive integer d there are arbitrarily large j satisfying x(j)^d ≤ j^(7d+1). For each fixed d, [SigmaGroin.necessary](SigmaGroinAll.lean#L90) extracts a sample of rough intervals and a second limiting scale at which one of three factor patterns recurs.

Each of the [three cases](SigmaGroinRow.lean#L46) has an input X and an output Y = b y² with y a large prime. The input has one of the following forms.

* X = a(qr)², with distinct primes a, q, r.
* X = a q⁴ r², with distinct primes a, q, r.
* X = a(qrs)², with four distinct primes a, q, r, s.

Here a is prime and a ≡ 1 modulo 12. The [formal condition](SigmaGroinAll.lean#L51) requires one fixed case to recur for every positive tolerance and every finite depth. The witness includes a field E in which X is algebraic, while either some divisor of X or the next term escapes the relative algebraic closure. It also includes the independence conditions specific to that case.

## How the reduction works

The [sampling lemma](SigmaHarbourAll.lean#L150) first puts short pieces of the orbit in the range bounded by a ninth power. The [field extension argument](SigmaMooringAll.lean#L154) controls the total gain from adjoining further coordinates. For a mixed input, [SigmaBasalt.mixed](SigmaBasaltAll.lean#L587) recovers all three input primes, the output and the input divisor list when the input and any one of its primes are already algebraic and the specified gain is unavailable. This discards many possible failures of prediction.

Finally [SigmaGroin.recurring](SigmaGroinAll.lean#L58) synchronizes the tolerances and depths. Negating recurrence in all three cases gives three tolerances and three depth bounds. Taking a smaller common tolerance and a larger depth contradicts the available case at those parameters.

This reduces slow returns to a recurring obstruction. The argument here does not exclude all three cases or prove termination.

## Reproduction

Using the [pinned dependencies](README.md#reproduction), run

~~~sh
python3 -u check_murre.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~

The [independent run](checks/murre.log) rebuilt and replayed 916 OpenAI Math modules and all 2,680 selected applications with Lean 4.34.1. It checked 202 new axiom reports in the 21 added modules.
