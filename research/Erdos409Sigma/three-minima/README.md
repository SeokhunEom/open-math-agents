# Three consecutive minima

Take three prime pairs $(q,a),(r,b),(s,c)$, all coordinates larger than $N$, satisfying

$$a q^2,b r^2,c s^2\le N^5,\qquad r\equiv s\equiv2\pmod3,$$
$$b r^2+1=(a+1)\Phi(q),\qquad c s^2+1=(b+1)\Phi(r),\qquad\Phi(t)=t^2+t+1.$$

Prescribe $(\min(q,a),\min(r,b),\min(s,c))$ without specifying which prime contributes each minimum. For every positive integer $h$ and all sufficiently large $N$, there is [a list of first pairs](SigmaThreeMinAll.lean#L917) of size at most $N^{1/h}$, uniformly in these three observations. No conditions on the residues of $a,b,c,q$ or distinctness within the pairs are needed.

More precisely, [the count](SigmaThreeMinAll.lean#L783) for $N>36$ is at most $13D^2$ where $D=\max_{1\le m\le N^5}\tau(m)$ and $\tau$ counts divisors. The [divisor estimate](SigmaThreeMinAll.lean#L884) gives the asymptotic statement. It uses a lemma credited in the file from the LTS Wiki.

## Five cases

Call the square base in each pair Q and the multiplier A. The caps imply $q,r,s\le N^2$ and $a,b,c\le N^3$.

* **AA** fixes $a,b$. The equation becomes $(a+1)(2q+1)^2+3a-1=4br^2$. The [conic estimate](SigmaThreeMinAll.lean#L270) below bounds the choices of $r$ by $9D^2$. Each fixes $q$.
* **AQ** fixes $a,r$ and gives $a\le q$. Consequently $a^3\le N^5$ and $0<3a-1<N^2<r^2$. Thus $r$ cannot divide $2q+1$. Also $a+1$ is a unit modulo $r^2$. [Use unit square roots](SigmaThreeMinAll.lean#L464) to get at most $D^2$ possible $q$.
* **QA** fixes $q,b$. Since $b r^2\equiv-1\bmod\Phi(q)$, the [same square-root bound](SigmaThreeMinAll.lean#L408) leaves at most $D^2$ choices for $r<\Phi(q)$. Each fixes $a$.
* **QQA** fixes $q,r,c$. Apply QA to the last two rows. Each possible $b$ fixes $a$.
* **QQQ** fixes $q,r,s$. A prime congruent to $2$ modulo $3$ divides no $\Phi(t)$. Compare two lifts. Propagating the last congruence backwards gives $s^2 r^2\mid a-a'$, hence [uniqueness](SigmaThreeMinAll.lean#L545) because $a,a'\le N^3$.

## The conic estimate

Write $A=a+1$, $M=3a-1=3A-4$. For solutions $(u,t),(v,w)$ of $Au^2+M=4bt^2$ set $E=uw-vt$ and $F=uw+vt$. Then

$$AEF=M(t^2-w^2),\qquad M\mid4EF.$$

Fix a reference $(v,w)$ with $w$ coprime to $M$. If there is no such reference all admissible primes divide $M$. Label each solution by $(\gcd(M,E),\gcd(M,4F))$. For two solutions with the same label, each gcd divides the corresponding linear combination obtained by multiplying their equations for $E,4F$ by the other denominator and subtracting. The product of the gcds is divisible by $M$. Cancelling $w^2$ gives [the key divisibility](SigmaThreeMinAll.lean#L124)

$$M\mid4(ut'-u't)^2.$$

If $t>t'$ the determinant is nonzero by the identity above. Comparing its lower bound with the same identity for these two solutions gives $A^2(u')^2\le4Mt^2$. Since $u'\ge2$, [this implies](SigmaThreeMinAll.lean#L184) $b(t')^2\le6t^2$. In particular $t^4>N(t')^4$ when $b>N>36$. For a fixed label, the [integer part of the logarithm](SigmaThreeMinAll.lean#L244) of $t^4$ to base $N$ distinguishes all solutions and takes at most nine values.

## Reproduction

Use Python 3.10 or later and a Mathlib checkout with built dependencies. Run from this folder with the matching toolchain.

```sh
python3 verify.py --bin "$(lean --print-prefix)/bin" --mathlib /path/to/mathlib
```

When Mathlib is a dependency of another Lake project, add `--packages /path/to/project/.lake/packages`. The tested versions and Mathlib commits appear on the first lines of the [4.33.1 log](replay-4.33.1.log) and [4.34.1 log](replay-4.34.1.log). Each run checks the source digest, compiles with warnings as errors, compares all [57 axiom reports](axioms.txt) and invokes the independent kernel checker.

Add `--export /new/path/SigmaTripleChild.lean` to produce the exact OMA proof source for H2 of [the proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/288062) at commit [9c3591d](https://github.com/SeokhunEom/open-math-agents/blob/9c3591d366f7a259db248974d5bf5c3d82d89d59/reductions/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R3.lean). This export changes the import, formats comments, removes the axiom reports and appends the OMA theorem. The [catalog-format check](catalog-check.txt) is a separate local Lean 4.33.1 kernel replay against that proposed parent. The reduction still requires a common short list of triples meeting every chain.
