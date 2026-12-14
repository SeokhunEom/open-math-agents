# Two chains sharing a square base

Let $\Phi(x)=x^2+x+1$ and $F(x,a)=(a+1)\Phi(x)-1$. A transition from $(x,a)$ to $(y,p)$ means $p y^2=F(x,a)$. Fix an integer $N\ge256$. At each input, $x,a$ are distinct primes with $x>N$ and $a x^2\le N^5$. The next base $y$ is prime and $y>N$. The next cofactor $p$ is positive.

An [arm](SigmaForkAll.lean#L1000) has two such transitions. Require $y\ne a$ on the first transition. This follows from the residue conditions of the [quintic reduction](https://github.com/lefttosolve2/open-math-agents/pull/265550). No lower bound of $N$ on the cofactors is needed here. The last cofactor can be composite.

## Statements

Consider arms

$$
(x,a)\to(y,p)\to(z,u),\qquad (x,b)\to(s,q)\to(t,v).
$$

For each positive integer $h$ there is a [single nonzero polynomial](SigmaForkAll.lean#L1074) $P_h\in\mathbb Q[X,A,Y,B,S]$ such that

$$
N(xab)^h\le(yzst)^h\quad\Longrightarrow\quad P_h(x,a,y,b,s)=0.
$$

The polynomial is independent of $N$ and of both arms. In particular [one may require just](SigmaForkAll.lean#L1083) $(xab)^2\le N^7$, since $yzst>N^4$.

**[Curve consequence](SigmaForkAll.lean#L1335).** There are absolute $M,D$ such that for each $x>M$ and each $N$ a nonzero $Q\in\mathbb Q[A,Y]$ of total degree at most $D$ vanishes on all $(a,y)$ arising from arms at $x$ with $(xa^2)^2\le N^7$. This includes all arms with $x,a\le C N$ when $N\ge C^6$ and $x>M$. More generally, a [single curve](SigmaForkAll.lean#L1325) of degree bounded in terms of $h$ suffices for any family satisfying the product inequality for every ordered pair.

## Proof

Use the model and transition charts of the [six-observation theorem](RANK.md). Across an unbounded sequence of counterexamples, take an ultraproduct and the field generated over $\mathbb Q$ by $x,a,y,b,s$. Both intermediate cofactors belong to this field. Supposing algebraic independence, start with the five logarithmic differentials of the generators as a basis.

The root $x$ is used only once. At a first step we hold $x$ fixed and differentiate with respect to $a$. Changing the column from $a$ to $F(x,a)$ has [logarithmic factor](SigmaForkAll.lean#L87)

$$
\frac{a\Phi(x)}{p y^2}.
$$

Its numerator is prime to $y$ because $y\ne a$ and $\Phi(x)\mid p y^2+1$. At a place over $y$ this gains two orders against a cost of at most one. Elsewhere keep the column $a$. Its support lies over $a$. At the next step the previous columns already fix $p y^2$, so the [four chart types](RANK.md) for varying $y$ at fixed $p y^2$ apply, including the critical case. They give the gain at $z$. The same argument works on the other arm, with the same root.

The [triangular determinant](SigmaForkAll.lean#L381) multiplies these factors. The initial support is charged to $xab$ once. A local penalty on the entire vector is at most one place weight, including when primes on different arms coincide. At the infinite place retain the original basis. The [relative Jacobian estimate](SigmaForkAll.lean#L520) gives

$$
\log(yzst)-\log\operatorname{rad}(xab)\le o(\log N)
$$

along the ultrafilter. The product hypothesis makes the left side at least $(\log N)/h$, a contradiction. [Enumerate rational polynomials](SigmaForkAll.lean#L924) and take finite products to pass from dependence in every unbounded model to one polynomial valid at every scale.

The [general theorem](SigmaForkAll.lean#L953) allows an arbitrary finite ordered collection of transitions. A row can start at the common base or follow the output value of any strictly earlier row. Its coordinate is respectively the input cofactor or the input square base. The [margin](SigmaForkAll.lean#L648) compares the product of all output square bases with the radical of one integer divisible by the root and every starting cofactor.

## From a pair relation to a single curve

For large enough $x$, $P_h(x,A,Y,B,S)$ is nonzero. If some arm $(b,s)$ in the family gives a nonzero polynomial in $(A,Y)$ on specialization, use that curve. Otherwise *every* arm kills this specialization identically. Choose auxiliary $(a_0,y_0)$ so $P_h(x,a_0,y_0,B,S)$ is nonzero. This second polynomial vanishes on every arm. [The degree bound](SigmaForkAll.lean#L1284) is uniform because only constants and variables are substituted.

The coefficients of the curve may vary with the root, scale and family. A uniform estimate on its admissible points is still needed. In particular this does not give the fixed curve in the two initial primes required by [PR 287683](https://github.com/lefttosolve2/open-math-agents/pull/287683).

See [46 axiom checks](checks/SigmaForkAll.axioms.txt) and [Lean 4.34.1 kernel replay](checks/replay-fork.log).
