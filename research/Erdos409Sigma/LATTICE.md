# Two restrictions on polynomial paths

The [degree classification](RIGIDPATHS.md) leaves paths of degrees four and five. The first result below concerns the quadratic charts from degree four. The second counts integral samples on polynomials of arbitrary positive degree, including any coordinate of either kind of path.

## A congruence for quadratic charts

Consider a path with $K$ transitions, bases $q_i$ odd and cofactors $a_i\equiv1\bmod4$ for $0\le i<K$. The last base is also odd. Each cofactor is given by a quadratic $P_i$ in the base and each transition gives a polynomial identity. Then **the bases at positions $1$ through $K-2$ all agree modulo four**. The [abstract chain theorem](SigmaDyadicAll.lean#L428) and its [prime application](SigmaDyadicAll.lean#L494) require no height bound on the rational coefficients.

Write $\Phi(X)=X^2+X+1$. In one transition let $q,r$ be the two bases, $a=P(q)$, and $m=u/v\ne0$ the slope in lowest terms. For $R(X)=m(X-q)+r$ the identity is
$$
(P(X)+1)\Phi(X)-1=Q(R(X))R(X)^2.
$$
Let $z=uq-vr$, $D=z^2+zu+u^2$, and set
$$
A=(a+1)D^2-u^2(D-(2z+u)vr).
$$
Comparing the constant and linear terms at $X=z/u$ and the leading terms gives [two equations](SigmaDyadicAll.lean#L68) for the leading coefficients $L,M$ of $P,Q$.
$$
L(vrD)^2=A u^2,\qquad M(urD)^2=A v^2.
$$

The integer $D$ is odd. If $u$ is even then $A\equiv2\bmod4$. If $v$ is even then $A$ is odd. If both are odd then $A\equiv3-q\bmod4$. These [residues](SigmaDyadicAll.lean#L177) depend on the input cofactor condition only through $a\bmod4$.

Take a second edge with bases $r,s$ and put primes on its parameters. The common leading coefficient gives
$$
A(vv'sD')^2=A'(uu'rD)^2.
$$
If $u$ were even and $v'$ odd, the two sides would be $2$ and $0$ modulo four. If both were even, the two nonzero sides would have 2-adic valuations of opposite parity. Hence $u$ is odd. If $v'$ were even the right side would now be odd, which is impossible. [Every adjacent pair](SigmaDyadicAll.lean#L386) therefore forces the first numerator and the second denominator to be odd. On two interior edges all four slope entries are odd, so comparison modulo four gives $3-q\equiv3-r\bmod4$.

## Counting integral samples without a coefficient bound

Fix $d,k,h\in\mathbb N$ with $d,h>0$. For all sufficiently large $N$ let $P\in\mathbb Q[X]$ have degree $d$, $x\in\mathbb Z$, and $H\ge1$ an integer. For any set $S$ of nonnegative integers $t\le N^k$ with $P(t)\in\mathbb Z$ and $|P(t)-x|\le H$, the [uniform estimate](SigmaLatticeAll.lean#L653) is
$$
|S|^{dh}\le N H^h.
$$
The threshold is independent of $P,x,H$. The [list version](SigmaLatticeAll.lean#L664) includes every eligible nonnegative input for natural output and center.

Subtract the center and write the polynomial as $F/D$ with $F\in\mathbb Z[X]$, $D$ a positive integer. Write $\tau(D)$ for its number of positive divisors.

1. [Extract a progression](SigmaLatticeAll.lean#L132). Given $D\mid F(t)$ on $S$, there are $T\subseteq S$ and $v>0$ with $|S|\le|T|\tau(D)^d$ and all of $T$ in one residue class modulo $v$. For every $c\in T$ and every natural multiple $b$ of $v$, every coefficient of $F(c+bX)$ is divisible by $D$. To see this, take $q\in S$ and write $F(X)-F(q)=(X-q)G(X)$. Retain a largest fiber of $g=\gcd(D,t-q)$. On it $D\mid gG(t)$ by Bézout. Apply induction to $gG$ and take the lcm of its step and $g$. This loses at most a factor of $\tau(D)$ at each degree.
2. [Control the leading coefficient](SigmaLatticeAll.lean#L245). For an integral polynomial $J$ of degree $d$ and $|U|\ge2^d$ distinct nonnegative integer inputs with $|J(t)|\le H$, one has $|\operatorname{lc}J|\,|U|^d\le C_d H$, where $C_0=1$ and $C_{d+1}=6\cdot2^d C_d$. Subtract the value at the smallest node and divide by the corresponding linear factor. At least half the nodes are at distance at least $\lfloor |U|/2\rfloor$ from this node. The leading coefficient is preserved.
3. Reindex $T$ from its least element in steps of $v$. The leading coefficient after substitution in $F$ has magnitude at least $D$. Accounting also for small $T$ gives the [denominator-sensitive estimate](SigmaLatticeAll.lean#L384)
$$
|S|^d\le ((2^d)^d+C_d)H\tau(D)^{d^2}.
$$
4. For $|S|>d$, [interpolate](SigmaLatticeAll.lean#L461) from integral samples to choose $D\le N^{k d(d+1)}$. The divisor bound now absorbs the fixed factor and divisor count into $N^{1/h}$. The Lean source credits the divisor-counting argument from [OEIS A384336](https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603).

## Reproduction

The [standalone checker](check-lattice.py) builds SigmaArcAll, SigmaMovingAll, SigmaTurningAll, SigmaDyadicAll and SigmaLatticeAll in an empty directory. It checks the hashes, compares 331 + 48 + 101 + 27 + 38 axiom reports, and runs kernel replay on all five files. SigmaLatticeAll itself imports only Mathlib.

~~~sh
python3 check-lattice.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/built/mathlib
~~~

If the packages are elsewhere, add the option shown by the checker's help. See the logs on [Lean 4.33.1](checks/lattice-4.33.1.log) and [Lean 4.34.1](checks/lattice-4.34.1.log), the [dyadic](checks/SigmaDyadicAll.axioms.txt) and [sample-counting](checks/SigmaLatticeAll.axioms.txt) axiom reports and the [full research replay](checks/replay-lattice.log).
