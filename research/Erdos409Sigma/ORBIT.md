# A square transition with two different height bounds

## Algebraic theorem

Let $F\subset K$ be fields of characteristic zero, let $P,Q$ be commuting $F$-derivations of $K$, and let $c\in K$. Write
$$[x,y]=c(Px\,Qy-Qx\,Py).$$
Take finite-dimensional $F$-linear spaces $V\subseteq W\subseteq K$ with
$$[V,V]\subseteq V,\qquad [V,W]\subseteq W.$$
Suppose $1,a,b\in V$, $q\in W$ and
$$r=[a,q]\ne0,\qquad a+1\ne0,\qquad b r^2+1=(a+1)(q^2+q+1).$$
[**SigmaOrbit.transition**](SigmaOrbitTransition.lean) proves
$$ (a+1)^{-1}\in F[W]\qquad\text{or}\qquad r^{-1}\in F[W].$$

This allows $W$ to be much larger than $V$. It requires neither a bracket bound on two arbitrary elements of $W$ nor a prescribed position of $r$ in $V$. The latter is important when the cofactor $a$ is close to $N$ and the square base $q$ can be as large as $N^2$.

## Algebraic proof

[Extend scalars](SigmaOrbitExtension.lean) to algebraically closed constants, retaining the [action on both spans](SigmaOrbitSpans.lean). Use the notation
$$ A=a+1,\quad X=2q+1,\quad D=[A,-],\quad R=DX=2r.$$
The equation becomes
$$ bR^2=AX^2+3A-4. $$
If $b$ is a scalar multiple of $A$, the equation gives $1/A$. Otherwise proceed as follows.

1. **Locally finite elements.** For a derivation $D$ work in the sum of its [generalized eigenspaces](SigmaOrbitSpace.lean). Products stay in this algebra. A [unit is an eigenvector](SigmaOrbitUnits.lean) by comparison of the two extreme weights and of the nilpotent orders. At any prime of the algebra, every nonzero element has a [first derivative outside the prime](SigmaOrbitFirst.lean), allowing derivative order zero. This order is [additive on products](SigmaOrbitOrder.lean). In particular a nonzero eigenvector of nonzero weight translated by a nonzero $D$-constant has a simple zero at a prime, ruling out a [square in the fraction field](SigmaOrbitNonsquare.lean) even up to a nonzero $D$-constant.
2. **Removing nonzero weights.** Separate the finitely many relevant weights by a rational linear functional. If $X$ has a positive highest weight, the [leading term comparison](SigmaOrbitCoefficient.lean) forces the leading component of $b$ to be $sA$ with $s\ne0$, leaving only negative weights in $b-sA$. A lowest weight eigenvector $g$ of $V$ gives a [transverse derivative](SigmaOrbitDirection.lean) $E=[g,-]/[g,A]$. It satisfies $EA=1$, $Eb=s$, preserves the locally finite algebra for $D$, and terminates on $X,R$ because the numerator lowers weights on $W$ and annihilates the denominator. The [Taylor evaluations](SigmaOrbitObstruction.lean) at $A=0,4/3$ are incompatible. At zero, $B=b-A Eb$ is a unit of nonzero weight. At $4/3$, the square relation for $B+(4/3)Eb$ forces both specialized values of $X,R$ to vanish. Differentiating the original equation by $E$ rules this out. Reverse the weight functional to obtain [nilpotence on $X$](SigmaOrbitPositive.lean).
3. **The nilpotent case.** Let $d\ge1$ be the last index with $D^dX\ne0$. One gets $D^3b=0$ and $d^2D^2b=2A$. The [successive differential relations](SigmaOrbitCurvature.lean) have the form
$$2bD^{i+2}X+(2i+1)(Db)D^{i+1}X=(2A-i^2D^2b)D^iX.$$
Set $H=[Db,-]$. Then $HA=-2A/d^2$. In the locally finite algebra for $H$, specialize the $D$-Taylor polynomials at $-Db/D^2 b$ so the specialized $Db$ is zero. [Parity](SigmaOrbitParity.lean) makes one of the specialized $X,R$ zero. When $d>1$, the relations at $i=1$ and at the original equation force a contradiction at a [prime containing $3A-4$](SigmaOrbitVertex.lean), where this element has a simple zero. Hence $d=1$.
4. **An explicit inverse.** Now $DR=0$, $R Db=2AX$ and $HA=-2A$. Apply $H$ to the equation to obtain
$$8=R\big((Db)HX-(Hb)R-2bHR-2bR\big).$$
[Every factor](SigmaOrbitInverse.lean) belongs to the prescribed larger span. The [integrality argument](SigmaJacobianPlaneAll.lean) descends the inverse to the original algebra.

## Arithmetic application

In a rational ultraproduct with $N\to\infty$, let $F$ be the field of elements with logarithmic height $o(\log N)$. An element of [bounded height at cutoff $B$](SigmaOrbitPieces.lean) has denominator $N^{o(1)}$ and logarithmic height at most $B+o(\log N)$. The [prime application](SigmaOrbitIntegral.lean) uses $a,r>N$ to exclude both inverses in the algebra of elements of subpower denominator.

[**SigmaOrbit.criterion**](SigmaOrbitCriterion.lean) uses a generic pair $(a,q)$ in the [short-label sense](BRACKETBOUND.md). Suppose $a,b$ meet the cutoff $\log N$, and $q$ meets a cutoff $H$ between $\log N$ and $m\log N$ for fixed $m$. If the normalized Jacobian with $c=r$ and partials dual to $a,q$ preserves both required cutoffs on elements algebraic over $\mathbb Q(a,q)$, then $r$ is transcendental over $\mathbb Q(a,q)$. The proof uses [finite dimensionality](SigmaOrbitBox.lean) at both cutoffs. The preservation hypothesis remains a separate arithmetic problem.

## Verification

The algebraic theorem and its dependencies use only Mathlib. The [standalone checker](check-orbit.py) tests all 40 modules against their source digests and recorded axiom reports, and replays them with leanchecker.

~~~sh
python3 check-orbit.py --lean /path/to/lean --mathlib /path/to/mathlib
~~~

If Mathlib shares a packages directory with its dependencies, pass that directory with the --packages option. The [Lean 4.33.1 standalone log](checks/orbit-4.33.1.log) uses the same sources and reports as the [full 4.34.1 replay](checks/replay-orbit.log), which includes the arithmetic applications using OAI.
