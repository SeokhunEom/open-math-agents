# A finite test on a subspace of signed differences

Consider rational solutions to

$$a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1),\qquad 0\le i<k.$$

Fix a rational subspace $V\subseteq\mathbb Q^{2k}$ containing the vector of signed differences $(q_{i+1}-q_i,a_{i+1}-a_i)_{0\le i<k}$. We allow any initial $q_0,a_0$. A single edge $p$ will be selected by a test depending on the space. The result is a sufficient condition for H3 of [the reduction](https://github.com/lefttosolve2/open-math-agents/pull/285538).

## The test and the bound

Consider the linear coordinate functions on the space of inputs with differences in $V$, before imposing the recurrence. Use the following lists of functions.

* $D$ consists of the $k$ initial bases $q_i$ for $i<k$ and all $2k$ signed differences.
* $L$ includes all of $D$ and $a_i$ for $i<k$.

Write $H$ for the span of the $k$ homogeneous cubics $a_{i+1}q_{i+1}^2-a_iq_i^2$. For each of the two differences $d$ at the chosen edge $p$, [test](SigmaPencilAll.lean#L347) the inclusions

$$duv\in H\qquad(u\in D,\ v\in L).$$

They can be checked by linear algebra on the cubic coefficients after parametrizing $V$ and adding two initial variables. If they hold, the [rational pairs at edge $p$](SigmaPencilAll.lean#L357) number at most $B=(3k+1)(4k+1)$. For each positive integer $e$ and $N\ge B^{e+1}$, the [integer statement](SigmaPencilAll.lean#L395) provides a list $S$ meeting the chains with $|S|^{e+1}\le N^e$. In particular this test applies equally to all dimensions of $V$. The proof gives no guarantee that a given space has a passing edge.

## Why the list is short

Let $W$ be the span of the products $uv$ after adjoining one to each of the two lists. Its dimension is at most $B$. On solutions each leading cubic equals $(q_i+1)(q_i+a_i)\in W$. Thus [multiplication by either difference](SigmaPencilAll.lean#L292) preserves the restriction of $W$ to solutions. The terms of lower degree require only that both differences appear in both lists.

Take one solution for each of any finite set of distinct output pairs. The [restricted space](SigmaPencilAll.lean#L37) contains the indicator of each of these solutions. To isolate one point, start with the constant one. For each other point choose a difference separating it from the desired point. Subtract its value at the other point, divide by its new value at the desired point, and multiply the current function by the result. This retains membership, preserves the value one and sets the new unwanted value to zero. Linear independence of the indicators proves the bound.

## A separate test for lines

Fix $u_0=v_0=0$. Let $q_i=x+tu_i$, $a_i=y+tv_i$ with arbitrary rational $x,y,t$. Suppose that the five sequences

$$u,\quad v,\quad u^2,\quad uv,\quad u^2v$$

are linearly independent on $0,\ldots,k$, with componentwise products. Then there are [at most nine possible values](SigmaPencilAll.lean#L584) of $t$.

Indeed the sums of the leading cubics from the start through the edge before $i$ are

$$2u_i xyt+v_i x^2t+u_i^2yt^2+2u_i v_ixt^2+u_i^2v_i t^3.$$

The independence implies [membership of each monomial in the span](SigmaPencilAll.lean#L461). Use the nine functions $1,t,x,y,t^2,xt,yt,x^2,xy$. The recurrence gains lie in their span, and multiplication by $t$ preserves the restricted span. The same indicator argument proves the result.

As a [necessary condition](SigmaPencilAll.lean#L604) for ten distinct scalars, one therefore has a relation

$$\alpha u_i+\beta v_i+\gamma u_i^2+\delta u_i v_i+\epsilon u_i^2 v_i=0$$

with coefficients independent of $i$ and not all zero. This step alone leaves the dependent profiles open.

## Verification

The single file imports Mathlib. Use [Mathlib for Lean 4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) or [Mathlib for Lean 4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

~~~sh
python3 check-pencil.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/mathlib4
~~~

For a Lake dependency, add `--packages /path/to/project/.lake/packages`. The script checks the source digest, compiles with warnings as errors in a clean build directory, compares [27 axiom reports](checks/SigmaPencilAll.axioms.txt) and runs leanchecker. See the [4.33.1](checks/pencil-4.33.1.log) and [4.34.1](checks/pencil-4.34.1.log) logs.
