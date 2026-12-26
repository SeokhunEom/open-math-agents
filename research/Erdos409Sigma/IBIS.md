# Integer orders at varying primes

This extends [Grebe](GREBE.md) and [Swift](SWIFT.md). It constructs a valuation for a sequence of primes, and converts the four order estimates to inequalities in the ordered ring of integer germs. The results are conditional on the indicated trace and nonvanishing hypotheses. Establishing those hypotheses for long paths and summing over primes remain separate tasks.

## What is ignored by the valuation

Fix an ultrafilter on the naturals, a prime at each index and a positive integer germ a. Use the ordinary rational order at the selected prime at each index. Say x is good if n x ≥ −a for every standard natural n. Call x tiny if both x and −x are good. All comparisons below are comparisons of germs.

[The valuation subring](SigmaQuarticPlaceAll.lean#L226) consists of zero and the nonzero rational germs with good order. Its units are the nonzero germs with tiny order. Assume all standard positive integers have tiny order. For **any** positive non-tiny integer germ d, [Clean.model](SigmaQuarticPlaceAll.lean#L416) produces a characteristic-zero residue field and a scale of order d. No boundedness of d/a is required.

## Transfer of costs

The [gain](SigmaQuarticPlaceAll.lean#L508) of a chart is the order of the inverse determinant, reduced by one if either logarithmic coordinate has nonzero order. The three alternatives in Paid are treated separately.

1. For two valuation units the fee is tiny. Indeed if charged, one is bounded by the sum of the absolute values of the two integer orders.
2. An extra unit of the scale covers one ordinary unit since d is a positive integer germ.
3. A nonzero inverse determinant with zero residue has strictly positive integer order. [Models.pays](SigmaQuarticPlaceAll.lean#L458) shows it pays for the fee even if there is no prescribed positive multiple of d.

[The four expressions](SigmaQuarticPlaceAll.lean#L654) give retention of the leading coefficient order, a balance using U − 1, the late bound for dependent observations and the bound using two charts. [Models.pair](SigmaQuarticPlaceAll.lean#L724) is the last of these transfers. The output is a good integer germ. The reference a may be chosen in a contradiction argument independently of the scale d.

## Verification

Run `python3 check-ibis.py --lean LEAN_BINARY --mathlib BUILT_MATHLIB` with `--packages PACKAGE_DIRECTORY` if needed. It checks the source hashes of four modules, matches 420 axiom reports including 66 new ones, and independently replays all four modules. The [4.33.1 run](checks/ibis-4.33.1.log) and [4.34.1 run](checks/ibis-4.34.1.log) record both pins.
