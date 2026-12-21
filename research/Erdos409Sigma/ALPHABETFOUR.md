# Four distinct ratios or superlinear factor complexity

Let $x_0>1$ and $x_{i+1}=\sigma(x_i)-1$. Assume that every unitary divisor of every term is congruent to $0,1,4$ or $9$ modulo $12$. Set $t_i=x_i/\operatorname{rad}(x_i)$. Write $P_a(n)$ for the number of different consecutive length-$n$ blocks in the sequence of ratios starting at $a$.

## Result

Suppose **some tail has at most three different ratios**. Then [SigmaAlphabetFour.direct](SigmaAlphabetFourPaper.lean#L46) gives the alternative

* some $x_i$ is squarefree, or
* $P_a(n)/n\to+\infty$ at every starting index $a$.

Indeed any two tails have a common suffix, so one may take the start of the three-value tail after $a$ in the formal statement. This strengthens [the earlier three-letter restriction](ALPHABET.md). It applies even when the ratios have repeated prime factors and when individual slopes are integral. [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) remains open.

## From the iteration to the word

Work in a hypothetical counterexample. The ratios from $a$ on are bounded by some $B$. Start sufficiently far out at $s\ge a$ where $x_s>B^4$. Write $X_i=x_{s+i}$, $c_i=t_{s+i}\operatorname{rad}(t_{s+i})$ and call each value of $c$ a letter. Then $X_i=c_i P_i$ for a prime $P_i>B^2$ coprime to $c_i$, and $1<c_i\le B^2$. We have $c_i=\gcd(X_i,(B^2)!)$ and

$$c_i X_{i+1}=\sigma(c_i) X_i+c_i(\sigma(c_i)-1).$$

Let $V(i,d)$ denote the reduced denominator of the product of $\sigma(c_j)/c_j$ on $i\le j<i+d$. If complexity fails to be superlinear, [the small prefix bounds](STARLING.md) hold. For each $H$ there are arbitrarily large $m$ with $V(0,d)\le 2^m$ for all $d\le Hm$. [SigmaAlphabetPhase.four](SigmaAlphabetPhasePaper.lean#L343) needs only those bounds on this word. By [earlier results](PUFFIN.md) distinct positions have different infinite suffixes, and by [the alphabet bound](ALPHABET.md) the word needs at least three letters. We exclude exactly three.

## Nonintegral slopes

A general [exit rule](SigmaAlphabetExitPaper.lean#L76) applies when a word repeats $p$ times for a prime $p$. If $p$ divides the next letter, then it already divides a letter in the repeated word. Otherwise each copy carries the starting residue of $X$ modulo $p$ to the next boundary by the same function. The first $p+1$ boundary residues include a repetition, so the last residue already occurred earlier. That residue is zero, forcing the prime into the earlier letter.

For three nonintegral slopes the [previous theorem](ALPHABET.md) gives two coprime letters with arbitrarily long constant runs that cannot abut one another. Each such run eventually ends at the third letter. Every prime of that third letter must divide both others by the exit rule. This is [impossible](SigmaAlphabetExitPaper.lean#L191).

## Integral slopes

The [single-prime theorem](SigmaSingleReaderPaper.lean#L134) gives a second obstruction. Suppose a finite state and $X_i\bmod p^k$ determine both $c_i$ and the next state. The exponent of $p$ in $V(0,n)$ must eventually grow at least linearly in $n$, contradicting the small prefix bounds.

To see this, compare two positions with the same state and residue. On identical stretches, the difference of the two $X$ values is multiplied by the product of the slopes. Thus the two words agree up to the first prefix whose reduced denominator uses $p$. As distinct positions have different suffixes, each recurring state and residue has a finite first hit, the same for all occurrences. There are only finitely many pairs. After an initial segment we can cut the word into bounded-length intervals each adding at least one to the signed denominator exponent. This proves the growth claim.

In particular, [no finite state](SigmaSingleReaderPaper.lean#L267) updated using the current letter can detect even one of the three letters before reading it. The other two could be distinguished with one prime-power divisibility test.

Now let $W$ divide $\sigma(W)$ and let $p$ be any prime factor of $W$. Write $B'$ for a letter following $W$ and $A$ for the remaining letter. As $\sigma(W)$ divides the next term plus one, $p$ does not divide $B'$.

1. If $p$ does not divide $A$, the residue modulo $p$ detects $W$. It evolves by the affine rule off $W$ and [resets](SigmaSingleReaderPaper.lean#L307) to $-1$ after $W$. Thus $p$ must divide $A$, and $W$ always leads to $B'$.
2. If $A$ never leads to $B'$, [track the residue](SigmaSingleReaderPaper.lean#L364) except immediately after $A$. At those exceptional positions $B'$ is already excluded. Elsewhere $B'$ is characterized by nonzero residue. The state can be updated, since only $B'$ needs the previous residue and $W$ resets it. Thus $A$ also leads to $B'$ somewhere.
3. Neither $\sigma(A)$ nor $\sigma(W)$ shares a prime with $B'$. If $B'$ has a nonintegral slope, at a deficient prime each $B'$ increases the signed denominator exponent and the other letters make no contribution. Among $n$ letters with $V(0,n)\le2^m$ this gives at most $m$ copies of $B'$ and $m+1$ copies of $W$. If $A$ divides $\sigma(A)$ it also always leads to $B'$. Otherwise at a deficient prime of $A$, each other letter can offset only a bounded number of copies of $A$. Either way $n=O(m+1)$, contradicting the prefix bounds.
4. Hence $B'$ divides $\sigma(B')$. A prime of $B'$ cannot divide $W$, and must divide $A$ by the same finite-state test. So $B'$ can lead only to $W$. Forced alternation contradicts separation of suffixes.

This proves the [exclusion of integral slopes](SigmaAlphabetPhasePaper.lean#L296) in the three-letter case.

## Verification

The [Mathlib checker](check_fourletters.py) compiles 13 modules in a clean build directory, checks all 361 axiom reports and replays each module in the kernel. This passed on Lean 4.33.1 and 4.34.1 with identical source files.

~~~sh
python3 -u check_fourletters.py --lean /path/to/toolchain/bin/lean \
  --mathlib /path/to/mathlib4
~~~

Use `--packages` for a separate Lake packages directory. The [complexity implication](SigmaAlphabetFourPaper.lean#L25) uses OpenAI Math and passed compilation with two axiom reports and individual kernel replay on Lean 4.34.1. The full [pinned setup](README.md#reproduction) covers 916 OpenAI Math modules and 2,471 application modules.

~~~sh
python3 -u check_alphabetfour.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
