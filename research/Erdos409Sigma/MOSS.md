# The state residue changes at most four times along a quartic path

In the prime chains of [Erdős 409, R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2), set
$$
X_i=a_iq_i^2,\qquad \Phi(t)=t^2+t+1,\qquad X_{i+1}+1=(a_i+1)\Phi(q_i).
$$

## The congruence

Consider a sequence of quadratics $P_i$ over the rationals, with $P_i(q_i)=a_i$, and nonzero rational slopes $m_i$ giving polynomial identities
$$
(P_i(T)+1)\Phi(T)-1=P_{i+1}(m_i(T-q_i)+q_{i+1})(m_i(T-q_i)+q_{i+1})^2.
$$
Assume only that the $q_i,a_i$ are integers prime to five. [**SigmaMoss.Path.bound**](SigmaMossPaper.lean#L841) proves
$$
\#\{i<L:X_i\not\equiv X_{i+1}\pmod5\}\le4 .
$$
There is no bound on the coefficients or on the denominators of the slopes. The bound includes the two endpoints and is independent of the size of the primes. [**SigmaMoss.quartic**](SigmaMossPaper.lean#L930) applies it to quartic walks of prime rows at levels $N\ge5$. The congruences modulo three and four are unnecessary here.

## Proof

Call a chart regular if the coefficients of $T^2$ and $T$ in $P_i$ have denominators prime to five. Its value at $q_i$ gives the remaining coefficient. Let $x=q_i$, $y=q_{i+1}$, $m=m_i$ and $w=x-y/m$. At $w$ the left side has a double zero. This fixes the value and derivative of $P_i$ there.

* If $m$ reduces modulo five, then [the input is regular](SigmaMossPaper.lean#L215). The denominator to check after scaling is $(mx-y)^2+(mx-y)m+m^2$. It is nonzero modulo five since $\Phi$ has no root and $y$ is a unit. When $m$ reduces to zero, the input polynomial reduces to a constant.
* If $1/m$ reduces to zero, [the output chart is regular and constant modulo five](SigmaMossPaper.lean#L255). The input cannot be regular. Otherwise $w$ would reduce to $x$, contradicting $X_{i+1}\ne0$ modulo five.
* At a regular input, a unit slope gives a regular output. A slope reducing to zero followed by a regular chart forces $X_{i+1}=-1$ modulo five by [testing the polynomial at zero and one](SigmaMossPaper.lean#L599).
* A slope reducing to zero may instead precede a pole. Write $n=m_{i+1}$ and $s=q_{i+2}$. Eliminate the middle chart by multiplying the second equation by the middle square. [The product $mn$ is integral at five](SigmaMossPaper.lean#L686), since otherwise evaluating at the preimage of the last zero would force $X_{i+2}y^2=0$ modulo five. Modulo five we obtain
$$
\big((a_i+1)\Phi(T)-1+y^2\big)\Phi(y)-y^2
 = a_{i+2}\big(mn(T-x)+s\big)^2 y^2 .
$$
This [covers both edges at once](SigmaMossPaper.lean#L734).

The [finite weight](SigmaMossPaper.lean#L360) in $\{0,1,2\}$ depends on the two nonconstant coefficients and the two observed primes modulo five. The Lean kernel checks three inequalities for the [constant output state](SigmaMossPaper.lean#L379), the [unit slope](SigmaMossPaper.lean#L449) and the [paired edges](SigmaMossPaper.lean#L527). Each step or pair decreases the weight by at least the number of changes. The [induction](SigmaMossPaper.lean#L778) allows one final unpaired edge, and one initial edge if the first chart is irregular.

## Application to actual signed differences

Fix $m\ge1$, $d\ge32$ and an individual degree bound $n$. At each sufficiently large $N$, take any family of at most $N^{1/(12d)}$ nonzero integer plane equations of degree less than $n$ in each variable. Use prime chains of $m+4$ transitions in the quintic box. Suppose

1. each of the first three pairs satisfies a listed equation, which can differ by row,
2. the state modulo five changes at least five times from index $2$ to index $m+2$,
3. some $2\le j\le m+2$ satisfies $X_j^d\le N^{5d-8}$.

[**SigmaMoss.signed**](SigmaMossListPaper.lean#L119) gives one list of at most $N^{1-1/(6d)}$ signed difference pairs hitting every such chain at one of its first three edges. The proof uses only $q_1,q_2\equiv2\bmod3$ among the prime residue conditions. The [rigid paths argument](RIGIDPATHS.md) and [size estimates](SHAPEBOUNDS.md) leave an exceptional list and two alternatives. The changes rule out a quartic path. A quintic path forces the reverse strict inequality at every inner position. The unrestricted difference question remains open.

## Verification

The congruence alone uses Mathlib. The same seven sources were checked with Lean 4.33.1 and 4.34.1. All seven axiom reports and module replay logs matched between versions. With the corresponding Mathlib environment, run

~~~sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in SigmaArcAll SigmaMovingAll SigmaTurningAll SigmaDyadicAll SigmaRecurrencePure SigmaOarPaper SigmaMossPaper
do
  lean -j2 -DautoImplicit=false -DwarningAsError=true -DrelaxedAutoImplicit=false -o "$out/$m.olean" "$m.lean"
  leanchecker --verbose "$m"
done
~~~

The application uses [the pinned OAI sources](README.md#reproduction). The [checker](check_moss.py) covers 916 external modules and 26 application modules.

~~~sh
python3 -u check_moss.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~
