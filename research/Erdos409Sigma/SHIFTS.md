# Repetitions of prime transitions under coordinatewise affine changes

Let $N$ be large, and take $H$ transitions on rows $(q_i,a_i)$, $0\le i\le H$, as in [SigmaTurning.Run](SigmaTurningAll.lean). All coordinates are prime and exceed $N$, and $a_iq_i^2\le N^5$. A transition $(q,a,r,b)$ from one row to the next satisfies

$$
br^2+1=(a+1)(q^2+q+1).
$$

Write $x\to_B y$ if $dy=cx+e$ for some integers $c,d,e$ of absolute value at most $B$ with $cd\ne 0$. Each coordinate of each transition can use a separate choice of these coefficients.

## Counting positions

[**SigmaLong.uniform**](SigmaRunCount.lean) gives absolute $d,M$ with $d>0$. For all $N\ge M$ and $B\ge 1$ with $B^d\le N$, mark those positions $i<H$ for which there are two more solutions to the transition equation, obtained by $\to_B$ on the four coordinates of the transition at $i$, such that the three output square bases are distinct primes above $N$. The number $t$ of marked positions satisfies

$$
t^{200641}< N^{200640}.
$$

The two other solutions can be arbitrary natural number quadruples subject to those conditions. In particular they can come from other runs.

Suppose now that $q_i\equiv 2\bmod 3$ throughout, and $(2B^2)^d\le N$. For a finite set $P$ of quadruples of natural numbers, call a transition covered if it can be obtained by $\to_B$ in each coordinate from one member of $P$. [**SigmaLong.templates**](SigmaRunTemplates.lean) bounds the number of starting positions of three consecutive covered transitions by

$$
(2|P|)^3+3t,\qquad t^{200641}<N^{200640}.
$$

The templates may change from step to step. If a finite set $C$ generates all $q_i,a_i$ under $\to_B$, then [**SigmaLong.diversity**](SigmaRunSeeds.lean) gives

$$
H\le 8|C|^{12}+3t+2.
$$

Here $t$ counts exceptions at the enlarged coefficient bound $2B^2$. These statements leave open the case of long runs with many unrelated coordinates. The exponents $d$ and the starting threshold are existential.

## Why affine changes are restricted

[**SigmaShift.triple**](SigmaShiftTriple.lean) works over any extension $L/K$ of fields of characteristic zero. Suppose each of $(q,a)$ and $(r,b)$ is algebraically independent over $K$. If three transitions, including the original, are related by invertible affine changes over $K$ in the four coordinates separately, two of the output square bases are proportional over $K$. The proof in the seven SigmaShift files only needs Mathlib.

Set $F=q^2+q+1$. After dividing out the leading coefficients a new transition takes the form

$$
(b+k)(r+s)^2+g=(a+1+h)G,\qquad G=cF+dq+f
$$

for constants in $K$. Eliminating $a$ gives $bD(r)=E(r)$ with

$$
D(R)=(R+s)^2F-R^2G,\qquad E(R)=(1+hF)G-F(g+k(R+s)^2).
$$

For $s\ne 0$, both sides of the quotient $E(r)/D(r)$ cannot vanish simultaneously. [The elimination at zero](SigmaShiftPole.lean) would give a polynomial relation over $K$ for $r$ with constant term $s^8$. Thus $a,b\in K(q,r)$, and $r$ is transcendental over $K(q)$.

If two distinct nonzero shifts were possible, their quotients would agree as rational functions of $R$. Comparing values and first derivatives at $R=0$ forces $(1+hF)G/F\in K$. Since $q$ is transcendental, $G$ must be a constant multiple of $F$. The formula for $b$ then places it in $K(r)$, a contradiction. A zero shift or a repeated shift gives the required proportionality.

## From fields to counts

If the count fails at arbitrarily large levels even with coefficients of subpower size, choose an ultrafilter on marked positions. [The position lemma](SigmaRunPosition.lean) uses the earlier bounds for moving plane curves to avoid every short list of bounded degree proper relations at both the input and output. [The independence lemma](SigmaRunFree.lean) converts this avoidance into algebraic independence of each row over the field of rational sequences of subpower height. The coordinate changes are defined over this field. Proportionality of two distinct primes greater than $N$ over that field is impossible by clearing denominators. This rules out the marked sample. A diagonal argument gives a fixed positive exponent for the allowed coefficient bound.

Two images of a single template are related by $\to_{2B^2}$. Outside the marked set there are therefore at most two possible output bases for each template. Under the residue condition [three consecutive bases determine the position](SigmaRunBases.lean) by coprime cancellation and strict increase of $a_iq_i^2$. Each marked position affects at most three starting positions. Finally take $P=C^4$ for the last estimate.

See [the replay instructions](README.md) for the Lean environment, hashes, axiom checks and kernel replay.
