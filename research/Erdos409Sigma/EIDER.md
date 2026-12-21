# Separation from every fixed rational function

For coprime integers $q,r>1$ write
$$
 D(q,r)=(q+1)r^2+(q^2+q+1)(r+1).
$$
Consider pairs such that every prime dividing $D(q,r)$ divides $q^2r^2-1$.

[**SigmaEider.both**](SigmaEiderAll.lean#L717) proves that for **every** $A,B\in\mathbb Q[X]$ with $A\ne0$ there are $\varepsilon>0$ and $N$ such that
$$
  q+r\ge N\quad\Longrightarrow\quad
  |B(q)/A(q)-r|\ge\varepsilon
$$
for all such pairs. Both constants can depend on the function. [The bound for fixed $q$](AXLE.md) allows us to make $q$ large by increasing $N$. In particular we can avoid all zeros of $A$.

## Application to the divisor sum

Start at $x_0>1$ with $x_{i+1}=\sigma(x_i)-1$. Suppose that every unitary divisor of each $x_i$ is congruent to $0,1,4$ or $9$ modulo twelve and that no term is squarefree. Define the repeated part of $x$ to be the product of $p^e$ over all primes with exact exponent $e\ge2$ in $x$.

[**SigmaEider.direct**](SigmaEiderAll.lean#L742) gives the same separation whenever the repeated part is constant at $q^2r^2$ for at least $2D(q,r)$ consecutive positions, with $q,r$ distinct primes. Indeed $D(q,r)=\sigma(q^2r^2)-q^2r^2$ and [the run lemma](SPOKE.md) supplies the prime divisibility condition.

## The missing arithmetic input in the graph argument

[**SigmaEider.support_size**](SigmaEiderAll.lean#L640) is independent of the iteration. Suppose $F\in\mathbb Z[X]$ is irreducible over $\mathbb Q$ with degree at least two. Given $\delta>0$, for sufficiently large positive integers $q$ and any positive integer $m$ divisible by every prime divisor of $F(q)$ we have
$$
 (1-\delta)\log q < \log m.
$$

For the proof, use $q,F(q)$ as logarithmic coordinates. Clearing the denominators in the one-variable differential gives the two entries $F(q)$ and $qF'(q)$. Their common divisor is bounded by a constant $c$ by Bézout. In the ultrapower of an unbounded sequence of arguments, the coordinate representing $q$ is transcendental over the rationals. The relative Jacobian bound of OpenAI Math, applied with scale $\log q$, gives the [uniform estimate](SigmaEiderAll.lean#L484)
$$
 \log|F(q)|-\log c-\log\operatorname{rad}(q|F(q)|)
   \le C+\tfrac{\delta}{2}\log q .
$$
Increasing $c$ if necessary, we have $q^2\le c|F(q)|$, and the radical is at most $qm$. This proves the claimed lower bound. In particular [Escape](SigmaEiderAll.lean#L660) holds, so [the graph argument](SORA.md) gives [separation](SigmaEiderAll.lean#L670).

## Verification and scope

Use Lean 4.34.1 with the [OpenAI Math source](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) and the Mathlib revision pinned in [the verification script](check-eider.py). Run

~~~sh
python3 -u check-eider.py --lean "$LEAN" --mathlib "$MATHLIB" --oai-root "$OAI_ROOT" --jobs 2
~~~

[The log](checks/eider.log) covers a clean build and kernel replay of all 916 OpenAI Math modules and eight application modules, including the 307 axiom reports for the applications.

This supplementary Lean result leaves finiteness of all coprime pairs under the prime divisibility condition open. It does not show that every counterexample contains long constant runs or settle [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).
