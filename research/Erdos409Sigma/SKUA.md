# Two fixed primes in the numerators and denominators of short intervals

Let $x_0>1$, $x_{i+1}=\sigma(x_i)-1$ and suppose each unitary divisor of every term is $0,1,4$ or $9$ modulo $12$. Assume no term is squarefree. This is the counterexample setting for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

Suppose $t_i=x_i/\mathrm{rad}(x_i)\le B$ for all $i\ge a$. Let $P(n)$ count the different length-$n$ blocks of the tail of $t$ beginning at $a$. Choose any $s\ge a$ with $x_s>B^4$. Put $c_i=t_{s+i}\mathrm{rad}(t_{s+i})$ and write

$$
 \frac{U(i,d)}{V(i,d)}=\prod_{i\le j<i+d}\frac{\sigma(c_j)}{c_j}
$$

in lowest terms.

## Simultaneous conclusion

If $P(n)/n$ does not tend to infinity, [SigmaSkua.dual_direct](SigmaSkuaPaper.lean#L81) gives **two distinct primes** $p,q\le B^2$ with the following property.

For each $e\ge1$, partition a suffix into consecutive nonempty intervals of length at most $L$. Group every $R$ consecutive intervals into a larger block, starting with the first interval. The partition and positive integers $L,R,C$ can be chosen so that for arbitrarily large $m$ both statements hold simultaneously for $r=p$ and $r=q$.

* At least $m$ of the first $Rm$ intervals have $r^e\mid V$.
* At least $m/C$ of the first $m$ larger blocks contain a nonempty subinterval with $r^e\mid U$.

The primes are independent of $e$. The partition and constants may depend on $e$. The four tests use the same $m$, but their witnessing intervals can differ. No claim of a positive lower density at all sample sizes is needed.

## Proof

The [uniform bound on the first large denominator](PUFFIN.md) allows a greedy partition. For every prescribed depth $K$, choose each interval of length at most $L$ with $V>((B^2)!)^K$. Since $c_i\le B^2$, each interval can be labeled by a prime $r\le B^2$ with $v_r(V)>K$. Track the signed exponent $h_r(n)=v_r(V(0,n))-v_r(U(0,n))$.

[Even without any complexity condition](SigmaTernPaper.lean#L675), either one fixed prime satisfies $n\le D v_r(V(0,n))$ for every sufficiently large $n$ and a constant $D$, or two fixed primes satisfy the denominator test at every depth on disjoint intervals. Indeed, if almost all labels coincide at every large sample size, the frequent label eventually stays the same. Its exponent grows linearly since the loss at any other step is uniformly bounded.

The [low complexity estimate](STARLING.md) gives arbitrarily large $m$ with $V(0,n)\le2^m$ for every $n\le Hm$, for each fixed $H$. Set $K=2(e-1)+3$ and take $R$ large compared with the number of primes and the maximum loss per interval. With $H$ large enough the first $Rm$ intervals lie in this range. Their endpoints have $h_r\le m$ and the initial heights are at least $-m$. [At least two labels](SigmaGullPaper.lean#L231) occur $m$ times each, since otherwise the most frequent label alone would force too large a net increase.

Write $k=e-1$. In a group of $R$ intervals with no drop exceeding $k$ between any two sampled endpoints, each selected rise increases the running maximum by at least $k+3$. The final value is within $k$ of that maximum. Each of the other groups costs only a bounded amount by the bound on the increments. [Summing over the groups](SigmaGullPaper.lean#L140) forces at least $m/C$ groups with a drop exceeding $k$. Each such drop yields the numerator test. Two applications of finite pigeonholing [fix the pair of primes](SigmaGullPaper.lean#L456) first over sample sizes and then over depths.

These necessary conditions leave termination open.

## Verification

The arithmetic and counting argument through SigmaGull.tail_dual uses only Mathlib. It takes the small prefix bound as a hypothesis. The [standalone checker](check_gull.py) compiled all seven modules and replayed them with 238 matching axiom reports on Lean 4.33.1 and 4.34.1.

~~~sh
python3 -u check_gull.py --lean /path/to/toolchain/bin/lean \
  --mathlib /path/to/mathlib4
~~~

Use `--packages` for a separate Lake packages directory.

SigmaSkua applies the earlier complexity theorem using OpenAI Math. Its five axiom reports passed compilation and individual kernel replay on Lean 4.34.1. For a full source rebuild covering 916 OpenAI Math modules and 2,464 application modules, follow the [pinned setup](README.md#reproduction) and run

~~~sh
python3 -u check_skua.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
