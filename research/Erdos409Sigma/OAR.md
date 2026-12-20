# Logarithmic length of a quartic prime path

Consider $k$ transitions between prime pairs $(a_i,q_i)$ with $a_i,q_i>3$, $a_i\equiv1\pmod4$ for $i<k$ and

$$a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1).$$

Suppose there are rational quadratics $P_i$ with $a_i=P_i(q_i)$ and nonconstant rational affine maps $u_i$ with $u_i(q_i)=q_{i+1}$, satisfying the **identities**

$$(P_i(X)+1)(X^2+X+1)-1=P_{i+1}(u_i(X))u_i(X)^2.$$

If all primes are less than $2^d$, [SigmaOar.bound](SigmaOarPaper.lean#L2142) gives

$$k\le 8d+10.$$

No coefficient height enters this bound. In particular, in the [quartic walk model](TURNING.md) with $N\ge3$, both primes larger than $N$ and $a_iq_i^2\le N^5$, [SigmaOar.logarithmic](SigmaOarPaper.lean#L2186) gives $k\le 8\lfloor\log_2(N^3)\rfloor+18$. The existence of such charts for a general prime path is open. This is a partial result for [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination).

## Regularity at two

Write $u_i(X)=m_i(X-w_i)$ and let $L_i$ be the quadratic coefficient of $P_i$. On interior transitions $1\le i\le k-2$, the [adjacent-step lemma](SigmaDyadicAll.lean#L415) makes $m_i$ a unit at two. Consequently $w_i$ is even locally. With $D=w_i^2+w_i+1$, comparison at the double zero gives

$$P_i(X)+1=L_i(X-w_i)^2-\frac{2w_i+1}{D^2}(X-w_i)+\frac1D,\qquad L_i=L_{i+1}m_i^4.$$

Substituting the odd primes shows $L_i$ is even locally. Write $E_i=L_i/2$, $c_i=w_i/2$, $b_i=(m_i-1)/2$. Matching the linear and constant coefficients at the next edge [gives](SigmaOarPaper.lean#L1700)

$$b_i=-E_i+2R_i,\qquad c_i=E_i+2S_i,$$

where $R_i,S_i$ are polynomials over the integers in current and next parameters and the inverses of the corresponding units $D$. The half-differences of $E_i,q_i$ also have such expressions.

Call a list regular to order $r$ if its iterated half-differences up to order $r$ are integral at two wherever defined. Addition, multiplication and reciprocation of units preserve the order by the difference product rule. Multiplying by two gains an order since $\Delta(2f)/2$ is the difference of two shifts. Thus the equations for $E,q$ increase the order first, then those for $b,c$ increase it too. [Induction](SigmaOarPaper.lean#L1841) costs only one spare edge per order. The formula for $P_i$ transfers this conclusion to $a$.

## From local divisibility to an exact polynomial

Let $\delta=\Delta/2$. The stride-two operator $f(i)\mapsto(f(i+2)-f(i))/4$ equals $\delta+\delta^2$. After $d$ iterations on a sequence of integers regular to order $2d$, the result is dyadic and integral at two, so it is an integer. Each iteration at least halves the ordinary supremum norm. An initial bound strictly below $2^d$ therefore [forces vanishing](SigmaOarPaper.lean#L2007).

On each parity class the [Newton expansion](SigmaOarPaper.lean#L2062) now recovers both sequences with degree at most $d$. If $k\ge8d+11$, there are $6d+9$ regular values starting at index one. They suffice to interpolate the transitions and produce a two-step cycle of polynomial states with a unit translation. The [translated-cycle obstruction](SigmaRecurrencePure.lean) excludes this [configuration](SigmaOarPaper.lean#L2108).

## A separate congruence at three

If also $a_i\equiv1\pmod{12}$ for $i<k$ and $q_i\equiv2\pmod3$ throughout, [SigmaTern.bases](SigmaOarPaper.lean#L1222) gives $q_{i+2}\equiv q_i\pmod{36}$ for $0<i$ and $i+5<k$. At three, the interior slopes are units and have a common sign modulo three. [The induced action](SigmaOarPaper.lean#L1123) on bases modulo nine is either the identity or the reflection $x\mapsto-2-x$. Combine two steps with the residue modulo four.

## Verification

Use a Lean environment with Mathlib, with a fresh output directory for each version. From this directory with the matching Lean binaries and Mathlib dependencies on the search paths, run

```sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in SigmaArcAll SigmaMovingAll SigmaTurningAll SigmaDyadicAll SigmaRecurrencePure SigmaOarPaper
do
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
  leanchecker --verbose "$m"
done
```

The six files were checked on Lean 4.33.1 and 4.34.1 with identical sources, printed axiom lists and module replay logs. All seven printed lists in `SigmaOarPaper.lean` contain only `propext`, `Classical.choice` and `Quot.sound`. Its SHA-256 is `c7e56d190fb4ddff7edc219958659d7213ebb2d0ab32db2b6c019c595fc4b307`.
