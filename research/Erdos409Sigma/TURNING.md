# Prime transitions on moving quadratic and cubic graphs

Fix $n$. There exists $L>0$ such that for every sufficiently large $N$, any set of at most $n$ graphs
$$
a=P(q),\quad \deg P\in\{2,3\}, \qquad\text{or}\qquad q=P(a),\quad \deg P=2
$$
admits [one list](SigmaTurningAll.lean#L1818) of at most $N^{24/25}$ exact pairs $(q,a)$ meeting every segment of $L$ transitions with all $L+1$ rows on those graphs. The pair on the list occurs before the last row of the segment. Different rows can use different graphs. The coefficients are arbitrary rationals, may change with the scale, and have no height bound.

The hypotheses are primes $q,a>N$, states $X=aq^2\le N^5$, and
$$
br^2+1=(a+1)\Phi(q),\qquad \Phi(q)=q^2+q+1
$$
for successive pairs $(q,a),(r,b)$. No residue conditions or inequalities between the two primes in a row are needed. The polynomial argument can be either prime, even the larger one.

These are all the nonlinear possibilities from [the moving plane curve estimate](SLAB.md). The theorem does not assume that the whole quintic problem has been reduced to these cases. In particular an input on a vertical line may have a prescribed smaller prime and a freely varying larger prime.

## Extracting polynomial identities

A [frame](SigmaTurningAll.lean#L487) gives $(q,a)=(Q(t),A(t))$ with one entry equal to $t$. Write $H=AQ^2$ for the state polynomial and $F=(A+1)\Phi(Q)-1$ for the output polynomial. Both have degree four or both have degree five. For successive frames $i,j$, the parameters satisfy $F_i(t)=H_j(t')$.

Take $B=\lfloor N^{1/24}\rfloor$. By the [separated polynomial estimate](SigmaTurningAll.lean#L453), in $t\le B^{42}$ and $t'\le B^{75}$ all but $2B^{23}$ ordered pairs satisfy $t'=R(t)$ for some polynomial with $F_i=H_j\circ R$ identically. Indeed the [moving curve theorem](MOVING.md) gives vertical lines and polynomial branches. A vertical line gives only boundedly many solutions, and so does a branch with no such identity, by counting roots. The degree comparison [forces $R$ to be affine](SigmaTurningAll.lean#L821) with nonzero slope and the state degrees to agree.

The larger input parameters cost another $2B^{23}$ possibilities. Here the other prime $x$ is at most $B^{42}$ and $x=P(t)$ with $P$ nonlinear. The same argument in the reversed order would give $X=P\circ R$, which is impossible by degree. Thus for each ordered pair of frames [at most $4B^{23}$ input pairs](SigmaTurningAll.lean#L1597) need be removed. A union over the ordered pairs still gives the required bound for large $N$.

## Degree four

If $a=P(q)$ is quadratic, write $P(w+x)=Lx^2+Kx+H_0$ at the zero $w$ of the affine next base $r=mx$. Set $s=w+1/2$ and $D=s^2+3/4$. Comparing the constant and linear coefficients gives
$$
(H_0+1)D=1,\qquad K D^2=-2s.
$$
For a quadratic $J$ let $V(J)$ be its value at the vertex. For the next cofactor graph $b=J(r)$ the remaining coefficients give
$$
m^2 V(J)-V(P)=1+\tfrac34L+sK,\qquad L=m^4\operatorname{lc}(J).
$$
Here $sK\ge-2/3$, $H_0\le1/3$, and $K^2\le3$. The presence of a point with $P(q)\ge3$ forces $L>-4/9$ by completing the square. Thus $V(P)/\sqrt{|L|}$ [strictly increases](SigmaTurningAll.lean#L230), including on downward parabolas. Lean uses an equivalent [rational comparison](SigmaTurningAll.lean#L158). No frame can recur in a degree-four walk.

## Degree five

Write the two highest coefficients of $H_i$ as $c_i,d_i$. The corresponding coefficients of $F_i$ are $c_i,d_i+c_i$ in both orientations. Set $z_i=t_i+d_i/(5c_i)$. For an affine change of slope $m_i$, [comparison](SigmaTurningAll.lean#L1013) gives
$$
c_i=c_{i+1}m_i^5,\qquad z_{i+1}=m_i(z_i+1/5).
$$
If the same frame occurs at $i,j$ and its $|c_i|$ is maximal, every suffix product of slopes from the segment has absolute value at most one. Their full product is one by injectivity of the fifth power. The [resulting bound](SigmaTurningAll.lean#L1185) is $|t_j-t_i|\le(j-i)/5$.

Induct on the number of frames. A sufficiently long block must meet a chosen maximal frame, since omitting it would give a walk on a smaller alphabet. Pick one such visit per block. Their prime parameters are distinct by strict growth of the states and have gaps bounded by twice the block length, say $D_0$. They must stay in a single interval of length $(D_0+1)!$. Indeed after each positive multiple of that factorial the offsets $2,\ldots,D_0+1$ are composite. This proves the [uniform length bound](SigmaTurningAll.lean#L1363), independently of the coefficients.

A second restriction in this degree is that [two reverse quadratic graphs cannot be adjacent](SigmaTurningAll.lean#L881) off the list at large scales. Writing the input cofactor as $t$, such an identity scales to
$$
x(U(x)^2+3)-(x-1)W(x)^2=r,\qquad x=(t+1)r/4,\quad r\ge3,
$$
with quadratics of equal leading coefficient $a$ and $U(x)=2q+1$ at the sample. If $v=W(0)$, [coefficient comparison](SigmaTurningAll.lean#L620) gives $v^2=r$, $a(16v-a)=192$, and $U(x)=a(x^2-x+1/8)-v(4x-3)$. In particular $av\ge12$, so for $t\ge23$ and positive $q$ one gets [$q>t^2$](SigmaTurningAll.lean#L780), contrary to $tq^2\le N^5$ with $t>N$.

## Reproduction

The [standalone checker](check-turning.py) builds SigmaArcAll, SigmaMovingAll and SigmaTurningAll in an empty directory. It verifies the source hashes and 331 + 48 + 101 axiom reports and invokes the kernel checker for each file.

~~~sh
python3 check-turning.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/built/mathlib
~~~

If needed add `--packages /path/to/project/.lake/packages`. See [Lean 4.33.1](checks/turning-4.33.1.log), [Lean 4.34.1](checks/turning-4.34.1.log), and the [full research replay](checks/replay-turning.log).
