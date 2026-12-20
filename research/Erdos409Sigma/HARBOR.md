# Simultaneous recovery for mixed prime transitions

This is a partial result for [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). A single field works for all admissible transitions from all of its elements. Freshness and one-dimensional dependence, which were hypotheses in [the previous result](FERRY.md), are now handled within the proof.

## A chain version

Use an ultrafilter $u$ on $j\in\mathbb N$ and a scale $M=M(j)\to\infty$. All arithmetic conditions below are eventual along $u$ for each fixed index separately. Write $G(z)=z^2+z+1$ and take fixed natural numbers $w,n$. Start with $0<X_0\le M^n$. At index $i$ we have $X_i=a(qr)^2$ and $X_{i+1}=by^2$ with $b>0$ and $y>M$ prime. Allow either of the following choices with the [exact Lean hypotheses](SigmaHarborMixed.lean).

* For [two primes](SigmaCargoCell.lean), $r=1$, $a,q$ are distinct primes, $q>M$, $X_i\le M^w$ and $X_{i+1}+1=(a+1)G(q)$.
* For [three distinct primes](SigmaCargoPair.lean), $M\le a$, $M<q,r$, $3X_i\le M^w$ and $X_{i+1}+1=(a+1)G(q)G(r)$. We also assume the [balance condition](SigmaQuotaCell.lean) $\max(a,q,r)^d\le M^{d+1}$ for the fixed integer $d$ from [SigmaQuota.degree](SigmaQuotaDegree.lean).

The choice may depend on both the index and the sample. The bounds $M\ge 256$ and $M\ge6w+1$ in the Lean cells hold eventually.

[**SigmaHarbor.recover**](SigmaHarborResult.lean). For each positive integer $m$ there is one label $L=L(j)$ chosen from lists of cardinality at most $M^{1/m}$ and a finite subset $T$ of the observed factor sequences $a_i,q_i,r_i$ in the rational ultrapower $U$. For **every fixed** $i$, the elements $X_i,a_i,q_i,r_i$ all lie in
$$
\operatorname{acl}_U\big(\operatorname{lookup}(M,L)(X_0,T)\big).
$$
The [lookup field](SigmaLookupAll.lean) permits values chosen from subpower-size lists given the scale and label. The conclusion is algebraic and does not prescribe a unique root or a computational decoder. There is no bound here on the size of $T$ uniform in $m$. A growing index $i(j)$ is outside this conclusion.

## A field closed under transitions

[**SigmaHarbor.seed**](SigmaHarborSeed.lean) constructs a relatively algebraically closed intermediate field $E$ of $U/\mathbb Q$ containing $X_0$ and the field $F$ of elements of logarithmic height $o(\log M)$. Each member of $E$ has logarithmic height $O(\log M)$. For every $m$ a finite subset of $E$, the seed and one short label as above recover all of $E$ algebraically. Its [closure property](SigmaHarborClosed.lean) is simultaneous and independent of the particular chain. Besides the three-prime step above, it includes the following extensions for a known positive integer factor $c\in E$.

* If $aq^2\in E$ and $by^2+1=c(a+1)G(q)$ with [the single-step bounds](SigmaCargoCell.lean), both $a,q$ and the output lie in $E$.
* If $qr\in E$ and $by^2+1=cG(q)G(r)$ with [the pair bounds](SigmaDuetCell.lean), both $q,r$ and the output lie in $E$.

[**SigmaHarbor.space**](SigmaHarborSpace.lean) works for a general initial set $S\supseteq F$ with [finite total cost](SigmaSequenceFuel.lean). It supplies a countable set $T_0$ with $E=\operatorname{acl}_U(\mathbb Q(S,T_0))$ and the corresponding recovery property over $S$.

## Proof outline

1. [Combine the local charts](SigmaReefMenu.lean) for the two simpler types of transition. If one of the factors is new over the current field, we can adjoin a new coordinate and obtain a full unit of gain in the simultaneous Jacobian inequality.
2. [Split the three-prime case](SigmaReefDichotomy.lean). Knowing any one prime reduces the problem to those simpler types. With two independent degrees of freedom we can first adjoin a coordinate at zero gain and then obtain a full unit. The remaining case has precisely the one-dimensional dependence needed for [the countability argument](FERRY.md).
3. For that case, combine a strictly positive gain with [the uniform grid estimate](SigmaHarborGrid.lean). One can obtain a gain $p>0$ while storing an alternative generator of height at most $C p\log M$ for a uniform $C$. In particular a positive gain arbitrarily close to zero suffices.
4. [Adjoin coordinates](SigmaHarborRun.lean) along a well order, giving full gains priority. A zero gain is allowed only if the next stage admits a full gain. The gains form a summable family by the simultaneous Jacobian estimate. Thus [only finitely many zero gains](SigmaHarborZero.lean) occur and every such path is countable. Recursion on an uncountable well order must [stop](SigmaHarborStop.lean) where no admission rule applies. At this point the relative algebraic closure has all the required closure properties.
5. Keep finitely many coordinates and [encode](SigmaHarborPackage.lean) the low-height replacements on the tail. [Recover](SigmaHarborRestore.lean) the original sequence in its original well order. Apply the result to the [mixed chain](SigmaHarborChain.lean), then [select a finite basis from the observed factors](SigmaHarborBasis.lean).

The argument does not exclude an infinite orbit and does not show that every orbit has the indicated factorization.

## Reproduction

Run [the checker](README.md#reproduction) with `--target SigmaHarborResult`. The import closure consists of 1341 application modules and 916 pinned OpenAI Math modules. The [individual checks](checks/harbor.log) cover 36 additional Lean 4.34.1 modules.
