# Two scaled square transitions

This standalone Lean theorem uses Mathlib. It is motivated by [the sigma termination variant of Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). Its hypotheses concern a differential field. Applying the theorem to prime chains requires additional estimates.

## Statement

Take fields $F\subset K$ of characteristic zero and commuting $F$-derivations $P,Q$ of $K$. For $c\in K$ write
$$
[u,v]=c(Pu\,Qv-Qu\,Pv),\qquad Dv=[q,v],\qquad \Phi(T)=T^2+T+1.
$$
Suppose $V\subset W$ are finite-dimensional $F$-subspaces of $K$ with $[V,V]\subset V$ and $[V,W]\subset W$. Fix $q,r,y\in V$, $b,x,a_1,a_2\in W$ and $s\in F^\times$. The [two square transitions](SigmaNoForkPure.lean#L4271) have the form
$$
br^2+1=a_1\Phi(q),\qquad xy^2+1=a_2\Phi(sq).
$$
Require
$$
D(br^2)=A r y,\qquad D(xy^2)=B y r
$$
for nonzero $A,B\in\ker D$. Assume $Dx\ne0$ and $uD^2u\ne (Du)^2$ for $u=b,r,y$.

[**SigmaForkFlowPure.Model.impossible**](SigmaNoForkPure.lean#L4464) rules out the following configuration. There is a subring $R$ of $K$ containing $\mathbb Q$, $A^{-1},B^{-1},b,Db,Dx$ and $D^i x,D^i y$ for every $i\ge0$. There are $t,w\in\ker D$ with
$$
xy^2-tbr^2=w\ne0.
$$
Whenever $w=uv^2$ with $u,v\in R$, we have $v^{-1}\in R$ and $u^{-1}\notin R$. For instance this last condition holds for an element of order one in a discrete valuation ring.

For the application in mind, take $a_1=a+1,\ a_2=a/s^2+1$ and $Da=ry$. Then $A=\Phi(q)$, $B=\Phi(sq)/s^2$, $t=B/A$. At $q=0$ the discrepancy
$$
w=\Phi(sq)-1-t(\Phi(q)-1)
$$
has linear coefficient $(s^3-1)/s^2$. This motivates testing the discrepancy at the input prime. The theorem alone gives no assertion about the existence of the required spaces $V,W$ in this application.

## Why only the zero weight occurs

[Extend the constants](SigmaNoForkPure.lean#L4430) to an algebraically closed field. Decompose elements of $V,W$ into generalized eigenvectors for $D$. Order the weights by an additive map to the rationals that separates the finitely many weights in use together with zero.

1. Suppose all weights of $r$ are strictly negative. Take a lowest weight eigenvector $g$ of $V$. The operator $E=[g,-]/[g,q]$ satisfies $Eq=1$, $Er=0$ and some power kills each vector of $W$. It preserves the algebra of finite sums of generalized eigenvectors of $D$. [Evaluate the finite Taylor series](SigmaNoForkPure.lean#L3891) at $\rho-q$ for a root $\rho$ of $\Phi$. The first equation yields an inverse of $r$ in this algebra. Every unit is an eigenvector by comparison of both extreme weights and their generalized eigenvector orders, a [contradiction](SigmaNoForkPure.lean#L3964). For $y$ use $\rho/s-q$.
2. Write $h(u)$ for the highest score. Thus $h(r),h(y)\ge0$. A derivative with nonnegative highest score has the same highest score as its primitive, since differentiation preserves every nonzero weight of the primitive. Hence $h(b)+h(r)=h(y)$ and $h(x)+h(y)=h(r)$. In particular $h(b)+h(x)=0$. The reversed order gives the same for the lowest scores, forcing $b$ and $x$ each to have just one weight.
3. If $h(r)+h(y)>0$, both leading products have nonzero weight. The same calculation on [generalized eigenvector orders](SigmaNoForkPure.lean#L4062) shows that the two cofactor orders sum to zero. This makes $b$ an eigenvector. Thus the highest scores of all four coordinates vanish. Reversing the order gives [only weight zero](SigmaNoForkPure.lean#L4198), so iterating $D$ eventually kills each of them.

## The nilpotent case

Write $\deg u$ for the degree of the Taylor polynomial in $D$. Then
$$
\deg b+2\deg r=1+\deg r+\deg y=\deg x+2\deg y.
$$
Both cofactors vary, so [both degrees are one](SigmaNoForkPure.lean#L3612), and $\deg r=\deg y=d\ge1$. The top derivatives of
$$
(Db)r+2bDr=Ay,\qquad (Dx)y+2xDy=Br
$$
give [the slope identity](SigmaNoForkPure.lean#L3729) $(2d+1)^2 Db\,Dx=AB$. Both slopes have inverses in $R$.

[Substitute](SigmaNoForkPure.lean#L3847) $-b/Db$ in the Taylor polynomials. Then $b$ vanishes, and the resulting $x_0,y_0$ satisfy $x_0 y_0^2=w$. The two equations imply
$$
2x_0(Dy)_0=4d(d+1)(Dx)y_0.
$$
This [forces an inverse](SigmaNoForkPure.lean#L3776) of $x_0$ in $R$, contradicting the assumption on $w$.

## Verification

Copy [the file](SigmaNoForkPure.lean) into the root of either matching Mathlib checkout with build products, then run

~~~sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SigmaNoForkPure.olean SigmaNoForkPure.lean
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" leanchecker --verbose SigmaNoForkPure'
~~~

The logs include the SHA-256 digest of the source, the Lean version, 235 axiom reports and a kernel replay.

* [Lean 4.33.1](checks/lean-4.33.1.log) with [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
* [Lean 4.34.1](checks/lean-4.34.1.log) with [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
