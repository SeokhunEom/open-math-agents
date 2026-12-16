# Logarithmically many rational rules for the third square base

Take the [prime chain](SAVING.md) with four transitions, keeping $X_j=a_j q_j^2\le N^5$ for $0\le j\le4$. Assume both primes are at most $N^{10/9}$ at $0\le j\le3$. Write $(a,q),(b,r),(c,z)$ for the first three pairs and $w=q_3$.

[**SigmaStateRules.logarithmic**](SigmaStateRulesLogarithmic.lean) gives absolute positive integers $k,d,L$ and, at every sufficiently large level, two finite sets:

* at most $N^{k/(k+1)}$ exceptional starting states $X_0$,
* at most $L(\lfloor\log_2(N^5+1)\rfloor+1)$ rational rules.

Every chain as above starting outside the exceptional set satisfies one of the rules
$$z=F(a,q,r)/G(a,q,r),\qquad G(a,q,r)\ne0,$$
where $F,G$ have rational coefficients and total degrees at most $d$. These lists are shared by all chains at that level, allowing merges. The [previous result](SHARP.md) uses three transitions and gives at most $N^{1/h}$ rules with a degree bound depending on $h$.

On a **single** prescribed nonzero polynomial equation in $a,q,r$ of bounded individual degrees, [**SigmaMenus.equations**](SigmaMenusEquations.lean) gives a constant number of rules outside a power-saving number of exceptional starting pairs. The constants may depend on the degree bound. The coefficients of the equation may change with $N$ without a size constraint. [The state version](SigmaStateRulesEquations.lean) takes an equation in $X_0,q,r$. The [saving theorem](SAVING.md) with $m=D=2$ gives a logarithmic list of such equations, since $NX_0^2\le N^8$ [holds here](SigmaStateRulesMargin.lean). Taking their union [preserves a power saving](SigmaStateRulesCost.lean).

## Descent of the scale factor

Work on a [broad sample](TABLES.md) with constant field $C$ and bracket $[x,y]=r(Px\,Qy-Qx\,Py)$ for partials dual to $a,q$ over $C$. The [three-transition argument](SHARP.md), applied twice, gives $S,S'\in C^\times$ with $[b,r]=Sz$ and, by the [chain rule](SigmaFrameChain.lean), $[c,z]=SS'w$.

Let $F\subseteq C$ be relatively algebraically closed in the ultraproduct. Suppose $r$ is algebraic over $F(a,q)$. Then $L=F(a,q,r)$ is [closed under the partials](SigmaFrameClosure.lean). In particular
$$Y=cz^2=(b+1)(r^2+r+1)-1,\qquad V=Sz=[b,r],\qquad J=[Y,V]=S^2z^2S'w$$
all belong to $L$. Since $J\ne0$, $Y,V$ are independent over $F$ and $J$ is [algebraic over $F(Y,V)$](SigmaFrameDominance.lean).

At the prime $w$, the residue of $z$ is transcendental over $C$ and $Y$ reduces to $G(z)=-z^3(z+1)/(z^2+z+1)$. If $S$ is transcendental over $F$, then $G(z)$ is [transcendental over $F(V)$](SigmaFrameFree.lean). Indeed one can move $S$ by a derivation over $F$ and correct it by a multiple of a partial over $C$ so as to fix $V$. Then $z$ moves, hence so does $G(z)$ as $z$ is algebraic over $G(z)$. Consequently all of $F(Y,V)$ is [integral at $w$](SigmaFrameJoint.lean). A nonzero algebraic element over this field [cannot vanish there](SigmaFrameLift.lean), by the constant term of its minimal polynomial. But $J$ vanishes at $w$. This proves $S\in F$ and [**$z\in F(a,q,r)$**](SigmaFrameDescent.lean).

## From fields to uniform rules

Consider the field of sequences determined by the level and a subpower label, using a single value for each label at each level. Take $F$ to be its intersection with elements of logarithmic height $O(\log N)$. This is a [relatively algebraically closed](SigmaLabelsClosed.lean) subfield of $C$, since finitely many possible roots can be reduced to one fixed index along the ultrafilter. The field of determined sequences is [linearly disjoint](SigmaLabelsDisjoint.lean) from the bounded-height field over $F$, by selecting bounded-height witnesses to linear dependence from the given data.

A [prescribed nonzero equation](SigmaLabelsEquation.lean) therefore implies dependence over $F$, even for unrestricted coefficients. Since $a,q$ are independent, $r$ is algebraic over $F(a,q)$. The same argument works with $X_0$ by a [change of coordinates](SigmaStateRulesIndependence.lean). The resulting rule for $z$ is [determined by the label](SigmaLabelsPredicted.lean). With the trivial label, [compactness](SigmaMenusUniform.lean) yields uniform bounds on the number and degree of rules and a power saving for the exceptions.

This does not bound the number of inputs satisfying a general rational rule or prove termination. See the [reproduction instructions](README.md) and [kernel replay log](checks/replay-menus.log).
