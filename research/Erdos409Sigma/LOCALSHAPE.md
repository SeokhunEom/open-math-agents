# Integral coefficients and translated returns along a quintic path

Consider pairs $(Q_i,A_i)$ of nonconstant rational polynomials in the same variable, indexed by $0\le i\le K$. Put $X_i=A_i Q_i^2$ and $\Phi(x)=x^2+x+1$. We assume polynomial identities
$$
X_{i+1}=(A_i+1)\Phi(Q_i)-1.
$$
The degree $d=\deg X_i$ is constant. A [set of inputs](SigmaIntegralPathsAll.lean#L404) $S\subset[0,N^2]\cap\mathbb N$ gives prime values greater than $N$ for both factors at every row, with $X_i(t)\le N^5$. The first two results below hold uniformly in the coefficients and in $K$.

## One substitution for the entire path

Fix positive $d,h$. For sufficiently large $N$, [either](SigmaIntegralPathsAll.lean#L518)
$$
|S|^{2dh}\le N(2^d)^{2dh},
$$
or there exist integers $u\ge0$, $v>0$ and $L\ne0$ such that **every** $Q_i(u+vY)$ and $A_i(u+vY)$ is a primitive integer polynomial. The leading coefficient of every $X_i(u+vY)$ is $L$, with
$$
(|L||S|^d)^h\le N^{5h+1}.
$$
For $d=5$, $h\ge2$ and $|S|^h>N^{h-1}$, [this gives](SigmaIntegralPathsAll.lean#L574) $|L|^h<N^6$.

* Apply the [lattice argument](LATTICE.md) only to $X_0$. [Retain](SigmaIntegralPathsAll.lean#L173) a set $T$ with $u+vT\subset S$, $|S|^{2dh}\le N|T|^{2dh}$ and integral coefficients for $X_0(u+vY)$. Outside the first alternative, $|T|>2^d$.
* Each factor takes at least two distinct prime values there by its degree. Consequently the content of each cleared numerator divides its denominator. Conversely, by multiplicativity of content, integrality of the product $AQ^2$ forces the combined denominator to divide the product of the contents with their respective multiplicities. This [forces equality for each factor](SigmaIntegralPathsAll.lean#L109).
* The recurrence now gives integral coefficients for the next state. [Induction](SigmaIntegralPathsAll.lean#L368) carries this conclusion along the path without discarding further inputs. The highest term is unchanged at each step since both coordinates are nonconstant. The [volume bound](SigmaIntegralPathsAll.lean#L465) on the first state bounds $|L||T|^d$ by a constant depending only on $d$ times $N^5$. The choice of exponent absorbs that constant and the loss in selecting $T$.

## Small affine relations between consecutive linear coordinates

In degree five, $(\deg Q_i,\deg A_i)$ is either $(1,3)$ or $(2,1)$. Write $\ell_i$ for the linear coordinate. In the integral parametrization the [consecutive relation](SigmaSmallStepsAll.lean#L200) is
$$
s\ell_i-c\ell_{i+1}=b,\qquad s,c\mid L,\qquad b^2\le 2|s|^5,
$$
where $s,c$ are the respective slopes of $\ell_{i+1},\ell_i$. At the rational root $w$ of $\ell_{i+1}$, $(A_i(w)+1)\Phi(Q_i(w))=1$. This bounds $|A_i(w)|$ by one. For $m=\deg Q_i$, $x=s^m Q_i(w)$ is integral and [clearing denominators](SigmaSmallStepsAll.lean#L91) gives
$$
x^2+xs^m+s^{2m}\mid s^5.
$$
The quadratic form bounds $x^2/2$ from above. Evaluation at $w$ bounds the constant $b$ in either orientation.

The relation pulls back to all rational parameters. In particular, for fixed $k>0$ and sufficiently large $N$, $|S|^{19k}>N^{19k-1}$ gives a [common bound](SigmaSmallStepsAll.lean#L398) $2\le B=2|L|^3$, $B^k\le N$. For every adjacent pair and every rational input giving natural values $x,y$ for its linear coordinates, there are positive integers $m,n\le B$ with $|mx-ny|\le B$.

## Recovering an entire row from three linear coordinates

Now work directly with an [integral path](SigmaLocalShapeAll.lean#L562) of degree five and common leading coefficient $L\ne0$. Assume $B\ge2$, $|L|\le B$, $2|L|^5\le B^2$ and that no two consecutive rows have quadratic base $Q_i$. This part needs no prime samples. If $K\ge B^{62}$, [there exist](SigmaLocalShapeAll.lean#L882)
$$
0\le i<j\le B^{62},\qquad |z|\le B^{66},\qquad
(Q_j(t),A_j(t))=(Q_i(t+z),A_i(t+z))\quad(t\in\mathbb Z).
$$
The shift may be zero in this statement.

Take three rows with $Q_{i+1}$ linear. Their three linear coordinates, the first orientation, the two first leading coefficients and a single sign bit [determine the entire first row](SigmaLocalShapeAll.lean#L377). At the zero $w$ of $Q_{i+1}$ the state $X_{i+1}$ has a double zero.

* If $Q_i$ is quadratic, $A_i$ is already known. The value $\Phi(Q_i(w))$ is fixed. The bit records whether $2Q_i(w)+1\ge0$, determining $Q_i(w)$. The vertex is impossible by the derivative identity and $A_i'\ne0$. Hence $Q_i'(w)$ is also fixed. The [quadratic is determined](SigmaLocalShapeAll.lean#L154) by these data and its leading coefficient.
* If $Q_i$ is linear, two candidate cubics differ by a polynomial of degree at most two with a double zero at $w$. Their difference is $cQ_{i+1}^2$, so the two middle cofactors differ by $c\Phi(Q_i)$. At the rational zero of the third linear coordinate those cofactors agree. Since $\Phi$ has no rational zero, [this forces](SigmaLocalShapeAll.lean#L253) $c=0$.

Translate each first row to an integer center where the linear coordinate has absolute value at most $B$. The next two linear values there have size at most $B^3$ and $B^5$ by the affine bounds. The resulting [finite table](SigmaLocalShapeAll.lean#L704) has at most $B^{59}$ entries. Each pair of consecutive starting positions offers at least one usable middle row. Two [matching entries](SigmaLocalShapeAll.lean#L826) therefore occur by position $B^{62}$, and [the distance between their centers](SigmaLocalShapeAll.lean#L636) is at most $B^{66}$.

## Scope and verification

These results concern exact polynomial identities. They do not assert that general prime trajectories admit such parametrizations, or that the original iteration terminates.

Run [check-localshape.py](check-localshape.py) for the seven-module proof chain. The script checks source digests and axiom reports and invokes kernel replay. See the logs for [Lean 4.33.1](checks/localshape-4.33.1.log) and [Lean 4.34.1](checks/localshape-4.34.1.log). The [full 4.34.1 replay](checks/replay-localshape.log) includes the 916 OAI modules and 55 applications. The seven-module verification uses only Lean and Mathlib.
