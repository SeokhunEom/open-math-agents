# Double-logarithmic length for prime chains away from the quintic boundary

Use the prime pairs in [Erdős 409, R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). Thus at rows $0,\ldots,K$ we have distinct primes $a_i,q_i>N$ with $a_i\equiv1\bmod12$, $q_i\equiv2\bmod3$, $a_i q_i^2\le N^5$, and on each edge
$$
 a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1).
$$

Let $D\ge8$ be an integer with $D^{2048}\le N$. Suppose that on every edge there exist integers $d,u,v$ with $du\ne0$, $|d|,|u|,|v|\le D$ and
$$
 d q_{i+1}=u q_i+v.
$$
The three coefficients may be chosen afresh at each edge. Write $\ell(x)=\lceil\log_2 x\rceil$ for $x\ge1$.

[**SigmaRazorbill.uniform**](SigmaRazorbillAll.lean#L697) gives an absolute $J$ such that if even one index $i$ with $i+2\le K$ satisfies $D^{600}a_i\le q_i^3$, then
$$
 K\le J+571200\,\ell(\ell(D)).
$$

[**SigmaRazorbill.band**](SigmaRazorbillAll.lean#L754) gives the following consequence. If the length exceeds this bound, all rows with $i+2\le K$ satisfy
$$
 N^5 < D^{600}a_iq_i^2,\qquad N<q_i<D^{120}N .
$$
For example, choosing $D=\lfloor N^{1/2048}\rfloor\ge8$, a single such row with $a_i q_i^2\le N^{4.7}$ suffices for the length bound, since $600/2048<0.3$.

## From one prime sample to an integral path

The [affine lift](SigmaAffinePrime.lean) constructs small rational polynomials $T_i$ such that $a_i=T_i(q_i)$ for $0\le i\le K-2$, together with identities linking their values under the affine changes. Its [degree comparison](SigmaAffineConstant.lean) and [lower bound](SigmaAffineDouble.lean) make every $T_i$ quadratic for $K\ge4$ under the one-row assumption.

Use the common denominator $x$ of the initial chart as the slope at the initial row, so $Q_0(t)=q_0+xt$. At each step multiply the slope by $u/d$ and keep $Q_i(0)=q_i$. Put $P_i=T_i(Q_i)$. We get the identities
$$
 P_{i+1}Q_{i+1}^2=(P_i+1)(Q_i^2+Q_i+1)-1.
$$
[At the first row](SigmaRazorbillAll.lean) substitution clears the denominator away from the constant term, which is already an integer. The common leading coefficient $L$ of $P_iQ_i^2$ equals $f_2x^3$, where $f_2$ is the quadratic coefficient of $xT_0$. Hence $0<|L|\le D^{2048}\le N$.

Each identity makes the next product integral. The following two content arguments [propagate integrality](SigmaRazorbillAll.lean#L515) of the separate polynomials.

1. Suppose $P,Q\in\mathbb Q[t]$, $PQ^2$ has integer coefficients and $P(0)=a$ is prime. Write $F=bP$ and $G=eQ$ with integral polynomials and positive integer denominators. Gauss's lemma and evaluation at zero give $be^2\mid\operatorname{cont}(F)\operatorname{cont}(G)^2$ and $\operatorname{cont}(F)\mid ba$. Thus $e^2\mid a\operatorname{cont}(G)^2$. The [square factor](SigmaRazorbillAll.lean#L74) forces $e\mid\operatorname{cont}(G)$.
2. Now $Q$ is integral with content dividing the prime $Q(0)=q$. The local chart gives $bP$ integral with $0<b<q$. Applying [the same lemma](SigmaRazorbillAll.lean#L93) to $(bP)Q^2$ gives $b\mid\operatorname{cont}(bP)$.

At each row both contents are one, since they divide the respective sampled primes and $L$. The base slope is coprime to the sampled base prime for the same reason. This gives [the sites](SigmaRazorbillAll.lean#L581) required by [the quartic length theorem](LOFT.md). Apply it with $B=D^{2048}$ and use $\ell(\ell(D^{2048}))\le\ell(\ell(D))+11$.

## Verification and scope

~~~sh
python3 check-razorbill.py --lean /path/to/lean --mathlib /path/to/built/mathlib
~~~

The script builds 72 modules in an empty directory, checks 1371 axiom reports and replays the kernel for each module. It uses three hash-checked temporary compatibility edits to older dependencies on 4.33.1 and accounts for a change in one axiom report in SigmaAffineDigits. The new source is the same on both versions. See the [4.33.1 log](checks/razorbill-4.33.1.log) and [4.34.1 log](checks/razorbill-4.34.1.log).

This result leaves open chains in the indicated boundary region, edges without small affine relations, and a length bound independent of $D$. It does not settle the signed hitting problem or termination.
