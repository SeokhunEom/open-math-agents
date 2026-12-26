# Finite chart sets for all rational primes

This extends the integer order estimates in [Ibis](IBIS.md). A chart may depend on the chosen prime and the sample. The finite set it belongs to can be fixed before either of these choices. This order of quantifiers matters for a subsequent application of a height bound to finitely many rational functions.

## Compactness with an explicit error term

For an unbounded ultrafilter on the naturals, let M be a rational sequence and let f be an integer-valued margin depending on the sample, prime and a witness from a countable nonempty family. Assume that for every prime sequence and every positive comparison germ a for which M and all fixed positive integers have tiny orders, some fixed witness makes f good.

[The compactness lemma](SigmaQuarticUniformAll.lean#L144) gives an ordinary natural n and a fixed finite nonempty set S. On a set of samples belonging to the ultrafilter, **each** prime r admits a witness in S with

    f ≥ −n ( |ord_r M| + |ord_r n!| ).

Otherwise enumerate the witnesses. Choose a diverging integer sequence of failing prefix lengths and a prime at each sample using [diagonal selection](SigmaQuarticUniformAll.lean#L12). Take a to be one more than the error allowance for that prefix. The factorial makes the order of every fixed positive integer tiny. Every fixed witness eventually fails and integrality bounds its margin above by −a, a contradiction.

## Application to a quartic path

[Supply](SigmaQuarticUniformAll.lean#L398) specifies the input for this stage. It requires one scale for the whole sequence at each test prime sequence and comparison germ. The [first two inequalities](SigmaQuarticUniformAll.lean#L442) cover the change in leading coefficient and the balance using the order of U − 1.

* In the dependent tail case, [dependent_tail](SigmaQuarticUniformAll.lean#L461) bounds the negative part of the order of U at a late row by the absolute order of the leading coefficient at a chosen cut plus the error.
* In the transcendental case [chart_ne](SigmaQuarticUniformAll.lean#L585) proves nonvanishing. [The finite selection](SigmaQuarticUniformAll.lean#L505) supplies a pair of charts from a fixed finite set, with the full unit charge in the two gains.

[The alternative](SigmaQuarticUniformAll.lean#L635) assumes the window bound used in [Swift](SWIFT.md). It is conditional on Supply and the basic row equations. This file does not establish the application to long paths, the necessary global height estimates or termination.

## Verification

Use `python3 check-avocet.py --lean LEAN_BINARY --mathlib BUILT_MATHLIB`, with `--packages PACKAGE_DIRECTORY` for a separate package directory. The script checks hashes, matches 464 axiom reports including 44 new ones and independently replays five modules. See the [4.33.1](checks/avocet-4.33.1.log) and [4.34.1](checks/avocet-4.34.1.log) logs.
