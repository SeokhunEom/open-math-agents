# Seven changes modulo five for a quintic polynomial path

Write $\Phi(Q)=Q^2+Q+1$ and $X_i=A_iQ_i^2$. Consider a finite path of rational polynomials in **one common variable** satisfying
$$
X_{i+1}=(A_i+1)\Phi(Q_i)-1.
$$
At each row either $\deg Q_i=1$ and $\deg A_i\le3$, or $\deg Q_i=2$ and $\deg A_i\le1$. Two quadratic bases may not be adjacent. Suppose both factors at the chosen input are units at five.

[**SigmaWillow.Trail.seven**](SigmaWillowPaper.lean#L1545) proves that the state at this input changes residue modulo five at most **seven times**. The proof translates the chosen input to zero. There is no size bound on the numerators or denominators of the coefficients. [**SigmaWillow.along**](SigmaWillowPaper.lean#L1591) applies the result to paths of prime pairs. For paths of degree four the earlier [bound of four](MOSS.md) is sharper.

## Two consequences for prime chains

Use the chains of [Erdős 409, step R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2) with $X_i=a_iq_i^2\le N^5$ and primes $a_i,q_i>N$. Fix $m\ge1$ and $n$. For each sufficiently large $N$ take any family of at most $N^{1/60}$ nonzero integer plane equations of degree less than $n$ in each variable. Mark a row when $(q_i,a_i)$ satisfies a listed equation. Different rows may use different equations.

* For $m+4$ transitions, mark the first three rows. Assume the state changes residue at least eight times from index $2$ through $m+2$. [**SigmaWillow.signed**](SigmaWillowListPaper.lean#L61) gives one list of at most $N^{47/48}$ signed difference pairs that hits every such chain at one of its first three edges. Only $q_1,q_2\equiv2\bmod3$ are needed among the prime residue conditions.
* For $8m+4$ transitions and the same three marks, [**SigmaWillow.minima**](SigmaWillowListPaper.lean#L353) gives a common list of at most $N^{47/48}$ triples of consecutive minima $\min(q_i,a_i)$ as in [R3.H1](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R3.H1). Either the list hits at $i\le2$, or there is an interval of $m$ edges starting at $2+bm$ for some $0\le b<8$ with one constant state residue $v\ne0$. Throughout this interval the inputs lie in a fixed set of at most two residue pairs given by
$$
(q_i,a_i)=(-1,v)\quad\text{or}\quad q_i^3=-v,\ a_i=-q_i\pmod5.
$$
Indeed $X_{i+1}-X_i=(q_i+1)(q_i+a_i)$, and cubing permutes the residue field. See the [linear factors](SigmaWillowListPaper.lean#L105) and [two possibilities](SigmaWillowListPaper.lean#L204). [The signed difference alternative](SigmaWillowListPaper.lean#L268) holds with the same interval conclusion. The minima theorem also gives a single-mark version with a small exceptional set of initial minima.

Both arguments use the [rigid paths theorem](RIGIDPATHS.md). The unmarked case and the constant-residue intervals are unresolved. These conclusions do not establish termination.

## Proof of the congruence

1. Choose a [common change of scale](SigmaWillowPaper.lean#L1026) in the variable so every linear coefficient of a base is integral at five and one becomes $1$. The samples at the origin remain unchanged.
2. If a quadratic coefficient has a pole, divide the base by that coefficient. The base reduces to $T^2$, so its square and its scaled cyclotomic factor reduce to $T^4$. In an incoming identity the other factor $\Phi(Q_{i-1})$ has nonzero constant coefficient modulo five. After [common coefficient normalization](SigmaWillowPaper.lean#L182), divisibility by $T^4$ would force a nonzero cofactor of degree at most three to vanish. This [rules out all interior poles](SigmaWillowPaper.lean#L430). At the first row the outgoing identity instead [forces the next state to be $-1$](SigmaWillowPaper.lean#L448).
3. Normalize all cofactors simultaneously. In the regular case the reduced identity uses $s=1$. If there is a pole we obtain $s=0$. In both cases it reads
$$
a_{i+1}q_{i+1}^2=(a_i+s)\Phi(q_i)-s
$$
over $\mathbb F_5[T]$, with every $a_i$ nonzero as a polynomial. The reduced state starts in degree at least two because one base has linear coefficient $1$ and the state degree cannot increase. It stays in the same degree until a reset, when the next state is the constant $-1$.
4. Two successive constant reduced bases are impossible while both states have degree at least two. In this case the original bases must both be linear. At the root of the second base, the value and derivative of the scaled first cofactor are integral at five. The reciprocal root reduces to zero. Solving the two equations for the highest coefficients [shows that the first cofactor reduces to a line](SigmaWillowPaper.lean#L611), a contradiction.
5. Encode each state by its five evaluations and its linear coefficient. A [rank](SigmaWillowPaper.lean#L746) also remembers whether the previous base was constant. The kernel checks the [quadratic-base](SigmaWillowPaper.lean#L803) and [linear-base](SigmaWillowPaper.lean#L827) inequalities on 14,304 eligible rows. In the regular case each change costs one rank unit. The homogeneous case charges one for every edge. An admissible state retains at least one unit at the end. The initial rank is at most eight, at most six if its observed residue is $-1$, and at most three in the homogeneous case.
6. [Sum the inequalities](SigmaWillowPaper.lean#L1465) up to a reset. The reserved rank of six pays for the shorter suffix starting at $-1$, on which the entire normalization can be repeated. The exceptional first edge in step 2 is handled by the same induction.

## Reproduction

[The rank generator](ranks_willow.py) reconstructs the numeral in the Lean file in eleven passes. This is optional. The inequalities are proved by kernel reduction independently of the generator.

The following eight sources use Mathlib alone. They have matching source files, axiom reports and kernel replay logs in Lean 4.33.1 and 4.34.1. Run in the corresponding Mathlib environment.

~~~sh
set -e
python3 ranks_willow.py
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in SigmaArcAll SigmaMovingAll SigmaTurningAll SigmaDyadicAll SigmaRecurrencePure SigmaOarPaper SigmaMossPaper SigmaWillowPaper
do
  lean -j2 -DautoImplicit=false -DwarningAsError=true -DrelaxedAutoImplicit=false -o "$out/$m.olean" "$m.lean"
  leanchecker --verbose "$m"
done
~~~

The list statements additionally use the [pinned OAI dependencies](README.md#reproduction). [The checker](check_willow.py) covers 916 external modules and 28 application modules.

~~~sh
python3 -u check_willow.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~
