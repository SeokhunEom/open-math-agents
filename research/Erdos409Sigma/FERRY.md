# Countability of genuinely new one-dimensional prime splits

This is a partial result for [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). The index set in this statement can be any well-ordered set. Countability matters when taking the closure under all admissible transitions in an ultrafield. An individual integer orbit of course already has natural-number indices.

## Main result

Work in the rational ultrapower $U$ along an ultrafilter on $j\in\mathbb N$, with $M=M(j)\to\infty$. Let $F$ be the field of negligible logarithmic height $o(\log M)$. Let $S$ consist of $F$ and an integer seed $1\le X_*\le M^w$. More generally [bounded total cost](SigmaSequenceFuel.lean) suffices, with $F\subseteq S$. All assertions on the samples are eventual along the ultrafilter and may be made separately at each index. Write $\operatorname{acl}$ for relative algebraic closure in $U$.

[**SigmaFerry.countable**](SigmaFerryCountable.lean). Let $I$ be well ordered, and set $E_i=\operatorname{acl}(\mathbb Q(S,q_j\mid j<i))$. Suppose every $i\in I$ gives a [transition](SigmaFerryStep.lean)
$$
X_i=a_i(q_ir_i)^2,\qquad
Y_i=(a_i+1)G(q_i)G(r_i)-1=b_i y_i^2,\qquad G(z)=z^2+z+1.
$$
The three distinct input primes are bounded above by $M^{w_i}$ for some natural $w_i$ which may depend on $i$. The output has a prime $y_i\ge M$ with $b_i$ a positive integer. Suppose that at every index

* $X_i\in E_i$,
* none of $a_i,q_i,r_i$ belongs to $E_i$,
* $r_i\in\operatorname{acl}(E_i(q_i))$.

Then **$I$ is countable**. There is no common lower bound required on the rates $\log a_i/\log M,\log q_i/\log M,\log r_i/\log M$.

[**SigmaFerry.recover_all**](SigmaFerryLabel.lean). Under the additional balanced [size hypothesis](SigmaQuotaCell.lean) of the [sequence theorem](SEQUENCE.md), the seed case has a stronger conclusion. For each integer $m\ge1$ we may keep a finite subset of the actual $q_i$ and one integer label from lists of size at most $M^{1/m}$. The relative algebraic closure of the [lookup field](SigmaLookupAll.lean) of that label together with the seed and the retained primes contains **all** five quantities $a_i,q_i,r_i,X_i,Y_i$ for every fixed index $i$. There is no order type restriction such as $I=\mathbb N$.

Neither result proves finiteness of the index set, covers arbitrary splittings of a known input, or rules out a nonterminating orbit.

## Removing the dependence on prime spacing

[**SigmaBeacon.exclude**](SigmaBeaconExclude.lean) is a separate obstruction over $\mathbb C$, using only Mathlib and its local helper modules. Fix $s\in\mathbb Q\setminus\{0,-1\}$. For sufficiently large distinct primes $p,q,r$ there cannot be a complex point $(A,Q,R)$ with
$$
A(QR)^2=p(qr)^2,\quad (A+1)G(Q)G(R)=1,\quad
-2(1+s)/(A+1)+(Q+2)/G(Q)+s(R+2)/G(R)=0
$$
at which each pair of the ratios $A/p,Q/q,R/r$ has equal positive powers or two positive powers multiplying to $1$. The [Lean hypotheses](SigmaBeaconAtMost.lean) use the equivalent cleared form of the last equation in the presence of the middle one.

1. [At least two](SigmaSpinPair.lean) of the complex coordinates have absolute value at most $2$. The associated ratios are inside the unit disk. Their relation must be equality of positive powers.
2. Consider any nonarchimedean valuation $v$ of $\mathbb C$ in multiplicative notation. If those ratios both have value greater than $1$, the third has value less than $1$. At most one of the input primes has value less than $1$. Thus at least one coordinate has value greater than $1$ and at most one coordinate has value $1$. If there is such a unit coordinate, a large input prime has value less than $1$, so $3,s,-2(1+s)$ all have value $1$ by [coprimality](SigmaBeaconWeights.lean).
3. Away from a unit coordinate, the factor $z+1$ or $G(z)$ has value at least $1$, strictly larger when $v(z)>1$. The corresponding logarithmic term has value at most $1$. At a unit coordinate the linear relation bounds the outstanding term as well. The identity $3=G(z)(1-(z-1)(z+2)/G(z))$ then [bounds the quadratic factor](SigmaBeaconRescue.lean) from below. The product of the three factor values would exceed $1$, a contradiction.
4. The selected ratios have equal powers, hence cannot expand at any valuation. [The valuation criterion](SigmaBeaconIntegral.lean) gives a nonzero algebraic integer. The relations make all three coordinates algebraic. Every complex embedding of the resulting number field [preserves the equations](SigmaBeaconTransport.lean) and puts at least two ratios inside the unit disk. At least one belongs to the selected pair, so **both** selected ratios have norm less than $1$ under every embedding. This contradicts [the existence of a conjugate of norm at least one](SigmaBeaconConjugate.lean).

## From the obstruction to the ordered family

Take a derivation $D$ killing $E_i$ and satisfying $Dq_i=q_i$. Its logarithmic slope $s_i=Dr_i/r_i$ is neither $0$ nor $-1$. If the slope has negligible height, then $Ds_i=0$ and [rationality](SigmaPitchStationary.lean) follows from the one-dimensional dependence. The three input primes diverge by freshness. The preceding obstruction and the [local derivative argument](SigmaBeamChoice.lean) now give [at least one full prime of gain](SigmaFerryStationary.lean). If the slope has non-negligible height, the [slope estimate](SigmaQuotaPrime.lean) gives a positive contribution directly.

[**SigmaFort.countable**](SigmaFortResult.lean) is the abstract step. Choose one positive contribution for each index. Its auxiliary tuple requires only finitely many earlier axes. Enlarge a finite set by its ancestors, prune the base to finitely many independent parameters, and retain the same logarithmic derivatives by uniqueness on algebraic extensions. The [simultaneous Jacobian inequality](SigmaFortJacobian.lean) bounds the sum by the initial field budget in the limit. Thus the contributions form a [summable family](SigmaFortSummable.lean). For balanced rows, enumerate the resulting countable set for the [coding argument](SigmaFerryEnumerate.lean), and use the **original** well order for [recovery](SigmaFerryRecover.lean).

## Reproduction

Run [the checker](README.md#reproduction) with `--target SigmaFerryLabel`. The import closure consists of 1305 application modules and 916 pinned OpenAI Math modules. The [individual checks](checks/ferry.log) cover 42 additional Lean 4.34.1 modules.
