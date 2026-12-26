# Growth below the sixth power

For $x_0>1$ let $x_{j+1}=\sigma(x_j)-1$. Assume every unitary divisor of every term belongs to the residue classes $0,1,4,9$ modulo $12$.

[SigmaCliff.sixth](SigmaCliffAll.lean#L368) proves that either a term is squarefree or for every fixed positive integer $d$,

$$x_j^d > j^{6d-1} \quad\text{for all sufficiently large } j.$$

The threshold may depend on $d$ and the orbit. Consequently, [R2.H2 is equivalent](SigmaCliffAll.lean#L391) to the following return property. For each allowed orbit one can find a single positive integer $d$ with $x_j^d\le j^{6d-1}$ at arbitrarily large indices.

## How the exponent is reached

1. At a missed transition of shape $a(qr)^2$, the [derivative bound](SigmaCapeAll.lean#L441) takes account of the individual logarithmic sizes of the three primes. The [limit over projected rows](SigmaCoastAll.lean#L841) yields a dependence on one squared prime.
2. To rule this out, [a simultaneous height estimate](SigmaStrandAll.lean#L155) charges a finite set of derivatives together. This leads to [polynomial representation](SigmaHeadlandAll.lean#L116) over the table field whenever the normalized size of the parameter is less than $5/4$.
3. The [shifted argument](SigmaCliffAll.lean#L202) then prevents this dependence on a shallow parameter. For a return below the sixth power the [size bounds](SigmaCliffAll.lean#L259) force such a parameter, giving the [contradiction](SigmaCliffAll.lean#L283).

The return property itself remains open. In particular, the result gives no lower bound by a fixed positive multiple of $j^6$.

## Reproduction

Using the [pinned dependencies](README.md#reproduction), run

~~~sh
python3 -u check_guillemot.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~

The [independent run](checks/guillemot.log) rebuilt and replayed 916 OpenAI Math modules and all 2,623 selected applications with Lean 4.34.1. It checked 174 new axiom reports in the 15 added modules.
