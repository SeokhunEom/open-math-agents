# Degrees and elapsed times in a chain of quadratic transitions

This [standalone Lean file](SigmaParulaAll.lean) studies equations arising from a proposed local analysis of [integral quartic paths](ALBATROSS.md). The results apply to the equations below. The connection from paths to these equations, an absolute path length bound and [Erdős 409 R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) are still open here.

## Exact degree

In a field of characteristic zero, a [chain](SigmaParulaAll.lean#L16) of depth zero has value 13. Extend a chain of value $r$ by taking a nonnegative integer $t$ and solving
$$
4z^2=4^t r(z^2+3),\qquad sD(z)=4N(z)
$$
where $D=z^4-2z^3-z^2+2z-4$ and $N=z^4-2z^3-4z^2+2z-13$. The extended chain has value $s$.

For any depth $n$, its value [generates a field of degree exactly $2^n$ over the rationals](SigmaParulaAll.lean#L548). Every auxiliary root and earlier value in its construction [belongs to that field](SigmaParulaAll.lean#L571). These conclusions require no height conjecture.

* Adjoining $z$ at most doubles the degree. The equations force $D(z)\ne0$.
* In the algebraic closure of the 13-adic field, the normalized [valuation of the value](SigmaParulaAll.lean#L158) is $1/2^n$. Each extension halves the valuation because $D$ is a unit near zero and the linear term of $N$ dominates there for $0<v_{13}(z)<1$.
* The first $2^n$ powers have pairwise distinct valuation classes modulo the integers, hence are linearly independent. This attains the degree bound.

## Affine prefixes

At entry to a chain of value $r$, impose $(s-1)^2+4^t r s=0$. Then $v_{13}(s-1)=1/2^{n+1}$, so [$s$ lies outside $\mathbb Q(\sqrt{-3})$](SigmaParulaAll.lean#L783).

A [run](SigmaParulaAll.lean#L827) from $u$ to $x$ applies $y\mapsto -1-ay$ repeatedly, choosing either root of $a^2-3a+3=0$ each time. Suppose $u(1+as)=-1$ for one such root. For fixed $s$ and $x$ there are [at most two run lengths](SigmaParulaAll.lean#L947). For each choice at the exit, two distinct lengths would force $u$ and then $s$ into the excluded field. For runs from $-1$, [the length is unique](SigmaParulaAll.lean#L1055) by reduction of the coordinates modulo three.

## Conditional timing bound

The [time](SigmaParulaAll.lean#L1197) of a chain increases by $t+2$ at each extension. The [window relation](SigmaParulaAll.lean#L1520) includes initial low steps, regular entries, affine prefixes, and runs from $-1$. If [the square test](SigmaParulaAll.lean#L1082) holds over every number field in the algebraic closure of the rationals, then for each fixed nonzero $P\in\mathbb Q[X]$ a [single time bound](SigmaParulaAll.lean#L1697) works over every characteristic-zero field and every starting value $x$ with $P(x)=0$.

The hypothesis asks for finitely many $t\ge0$ with $1-a4^t=by^2$ for fixed nonzero $a,b$. Apply it to each gap, including the entry gap. The degree bound limits depth over a fixed number field and the recovery theorem keeps all later parameters in that field. Finally embed the algebraic data into one algebraic closure, where $P$ has only finitely many roots.

## Reproduction

~~~sh
python3 check-parula.py --lean /path/to/lean/bin/lean --mathlib /path/to/mathlib4
~~~

Add the optional packages flag if dependencies are outside Mathlib. The same source passed 122 axiom-report comparisons and kernel replay on [Lean 4.33.1](checks/parula-4.33.1.log) and [Lean 4.34.1](checks/parula-4.34.1.log).
