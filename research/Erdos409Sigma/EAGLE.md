# Predicting every divisor over a power-length interval

This is a conditional result on [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). Assume a chain with no squarefree term and a [sample](SigmaSailSample.lean) of mixed [runs](SAIL.md). Write $V_i$ for the level, $p_i$ for the starting index, and $W_i=V_i^2$. Call data **listed** when for each $\delta>0$ a table of at most $W^\delta$ possibilities per level $W$ contains them along the sample ultrafilter.

[**SigmaEagle.realize**](SigmaEaglePaper.lean#L521) produces a fixed finite basis $Z$, an integer $a\ge0$, and listed programs. At each $i$ the program gives coefficient vectors for the input and for a set of at most [32](SigmaEaglePaper.lean#L384) divisor rows at each position. Simultaneously for every $j^{a+1}\le W_i$ along the ultrafilter,

* evaluating the input on the basis gives $x_{p_i+j}$,
* evaluating the divisor rows gives a **bijection** onto the positive divisors of $x_{p_i+j}$,
* summing the rows other than the unit gives the next input,
* the current integer is at most $W_i^5$ and all its nontrivial factors exceed the common cutoff.

The entire program is listed, including its path. The evaluated basis values can differ between samples sharing the same program.

## Why the prefix can grow

1. [Zinnia](ZINNIA.md) yields a finite linear space closed under taking divisors and successors **if** the current input already lies in that space. This conditional implication by itself iterates only a fixed number of times.
2. The [trial split](SigmaHeronPaper.lean#L130) and [alignment](SigmaRobinPaper.lean#L642) treat a single squared prime, a fourth power, and two distinct squared primes in one rule. A [rational divisibility argument](SigmaHawkPaper.lean#L124) rules out false double splits in the first case and controls the ambiguity of a true split in the other two.
3. [Build the divisor set](SigmaFinchPaper.lean) by adjoining prime factors one at a time. The [extension theorem](SigmaFalconPaper.lean#L64) gives one more valid step from any listed representation of the current input at a short offset.
4. [Local tests](SigmaSwanPaper.lean#L213) for each fixed prime pass through product and sum identities. A [counting argument](SigmaCranePaper.lean#L670) bounds the number of paths even for queries depending on earlier choices. Hence [every valid finite prefix can be encoded](SigmaEaglePaper.lean#L184) with listed data.
5. Take a maximal prefix subject to the size cap. If its length were below every fixed positive power, the encoded last input would allow one more step. [Maximality](SigmaEaglePaper.lean#L318) thus yields all short offsets, and [uniformization](SigmaEaglePaper.lean#L468) gives the stated power-length interval with injective evaluation.

## Verification

The eight new application files passed individual compilation and kernel replay with Lean 4.34.1 and 172 axiom reports. They use OpenAI Math in the [pinned setup](README.md#reproduction). To rebuild the 916 library modules and 2,598 application modules and replay them, run

~~~sh
python3 -u check_eagle.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
