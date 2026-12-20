# One short label for an infinite sequence of prime splits

This is supplementary work on [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). The [finite estimate](ECHO.md) allows choices to depend on the number of steps. The result here produces one set of replacements for an infinite sequence and permits an infinite field of initial parameters.

## Statement

[**SigmaSequence.recover_all**](SigmaSequenceResult.lean). Work in the rational ultrapower $U$ along an ultrafilter on the sample indices $j\in\mathbb N$. Take $M=M(j)$ tending to infinity along the filter. Let $F$ be the [field of negligible height](SigmaUltralogAll.lean), consisting of elements of logarithmic height $o(\log M)$. Take a starting integer $1\le X_*\le M^w$ for a fixed natural number $w$. All sample hypotheses are required on sets belonging to the ultrafilter. Write $\operatorname{acl}$ for relative algebraic closure inside $U$.

For $i\in\mathbb N$ let the [input data](SigmaQuotaCell.lean) satisfy
$$
X_i=a_i(q_ir_i)^2,\qquad
Y_i=(a_i+1)G(q_i)G(r_i)-1=b_i y_i^2,\qquad G(T)=T^2+T+1.
$$
Here $a_i,q_i,r_i$ are three distinct primes in $[M,M^{1+1/d}]$ for the [fixed integer $d$](SigmaQuotaDegree.lean) from the finite result, $y_i$ is a prime at least $M$, and $b_i$ is a positive integer. Define $E_i=\operatorname{acl}(F(X_*,q_0,\ldots,q_{i-1}))$. Assume the following [conditions](SigmaSequenceLedger.lean) for each $i$.

* $X_i\in E_i$.
* None of $a_i,q_i,r_i$ lies in $E_i$.
* $r_i\in\operatorname{acl}(E_i(q_i))$.

For **each** $m\ge1$ there are $k\in\mathbb N$ and one label $L=L(j)\in\mathbb N$ such that

1. There are finite sets $S_N$ satisfying $|S_N|^m\le N$ for all sufficiently large $N$, with $L(j)\in S_{M(j)}$ along the ultrafilter.
2. Write $F_L$ for the [lookup field](SigmaLookupAll.lean). Its rational representatives can be read, for every $h\ge1$, from lists depending on $M$ and $L$ of cardinality at most $M^{1/h}$. It contains $F$. Then all five quantities $a_i,q_i,r_i,X_i,Y_i$ for **every fixed index** $i$ lie in
   $$
   \operatorname{acl}\big(F_L(X_*,q_0,\ldots,q_{k-1})\big).
   $$

The choice of $k,L$ is common to all indices. The sets of samples on which the identities hold may depend on $i$. The conditions are imposed only at the selected splits. In particular this does not yet cover a general orbit or indices growing with the sample. Termination remains open.

## Proof

* Given a finite family, [retain a finite set](SigmaSequencePrune.lean) of the original parameters witnessing its algebraic relations and then a transcendence basis among them. The added parameters from $F$ have negligible total cost. The integer seed [contributes at most $w$](SigmaSequenceSeed.lean) in units of $\log M$. The [bound on the sum](SigmaSequenceAllowance.lean) follows from the finite estimate. [Exchange](SigmaSequenceExtend.lean) permits returning to the full parameter field.
* Let $p_i$ be the [infimum](SigmaParcelPrice.lean) of the nonnegative numbers $p$ such that a valid replacement $c_i$ has $h(c_i)\le p\log M$ along the ultrafilter. Every valid choice has eventual lower bound $(p_i-\epsilon)\log M$ for each positive $\epsilon$. Thus the [finite sums](SigmaParcelFinite.lean) of the $p_i$ are bounded and the family is summable. In fact this applies with any well-ordered index set. An observation needs [only finitely many ancestors](SigmaSequenceAncestors.lean), so the bound on the sum holds on cofinally many finite subsets. [Only countably many prices](SigmaSequenceBudget.lean) can be positive.
* [Choose](SigmaParcelTail.lean) replacements once with individual allowances $p_i+2^{-i}$. Given the desired label exponent, remove an initial segment leaving sufficiently small total allowance. The [integer encoding](SigmaParcelList.lean) of any fixed block of $t$ remaining rational entries costs at most $6$ times their total height plus $O(t)$ in logarithmic size. At each sample choose the [longest prefix](SigmaParcelCode.lean) of length at most $M$ fitting the label budget. This length tends to infinity along the ultrafilter. The [resulting list](SigmaSequenceLabel.lean) recovers each fixed replacement eventually.
* Starting from the actual first $k$ primes, [use the replacement identities](SigmaSequencePrefix.lean) to recover the remaining ones up to algebraic closure. The input and partner assumptions give [the other coordinates](SigmaSequenceCoordinates.lean) as well.

## Reproduction

Run [the checker](README.md#reproduction) with `--target SigmaSequenceResult`. Its import closure consists of 1263 application modules and 916 pinned OpenAI Math modules. See the [individual checks](checks/sequence.log) for the 28 additional modules using Lean 4.34.1.
