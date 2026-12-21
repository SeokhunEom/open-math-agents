# Simultaneous divisor recovery at moving offsets

This is a conditional theorem for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). It uses the uniform gain in [Orchid](ORCHID.md).

Let $x$ be a chain with no squarefree term and take a [sample](SigmaSailSample.lean) of [runs](SAIL.md) with initial indices $p_i$ and levels $V_i$ tending to infinity along $u$. Work in the rational ultrapower $U$. Call a sequence $j$ short if $j_i^k\le V_i$ along $u$ for each fixed positive integer $k$. Write $X_j$ for the class of $x_{p_i+j_i}$ and $F$ for the [field of table constants](SigmaTablesConstants.lean). Its elements have logarithmic height $O(\log V)$ and for every fixed $\delta>0$ fit lists of at most $V^\delta$ entries per level along $u$.

## Result

[**SigmaZinnia.capture**](SigmaZinniaPaper.lean#L361) gives a finite $T\subset U$ such that $E=\operatorname{acl}_U(F(T))$ contains $X_0$. For **every** short $j$,
$$
 X_j\in E\quad\Longrightarrow\quad X_{j+1}\in E
 \quad\text{and}\quad [a_i]\in E\ \text{whenever }a_i\mid x_{p_i+j_i}\text{ along }u.
$$

[**SigmaViolet.sample**](SigmaVioletPaper.lean#L301) gives the very same implications for a single finite-dimensional **linear space** over $F$ containing $1,X_0$. The [basis](SigmaVioletPaper.lean#L180) consists of observed divisors or successor states and stays independent over the larger field of table entries without a height bound. We use the level $V^2$ for this statement. [The short offsets](SigmaRouteScale.lean) and [the field $F$](SigmaRouteField.lean) are unchanged.

This implies unconditional inclusion at every fixed finite offset. For a variable short offset the hypothesis on $X_j$ matters. Ordinary induction need not reach a sequence of offsets tending to infinity. Growth beyond exponent five and R2.H2 are still open.

## Why the number of generators stays bounded

1. [Pack disjoint increments](SigmaIrisPaper.lean#L102) in each residue class and height band. For any countable set of short offsets a diagonal choice gives a common [radius](SigmaIrisPaper.lean#L312) $R=\lfloor V^{1/(k+3)}\rfloor$ with $R,k\to\infty$, eventually dominating each offset. The shapes hold through $2R$ at level $W=R^k$. Even with collisions of shifted positions, [full density survives](SigmaIrisPaper.lean#L481) since $WR^3\le V$. This gives marked transitions for all the chosen offsets.
2. If [capture fails](SigmaDahliaPaper.lean#L108), greedily select outputs $y_0,y_1,\ldots$ algebraically independent over $F$. Each input is algebraic over the initial state, the earlier outputs and a finite set of table constants. The outputs have bounded height, so independence extends to the unrestricted table field.
3. On **one** [refinement](SigmaPeonyPaper.lean#L200), fix $V,W$ and share all the selected table constants across copies. For every $k,m$ one can then [choose $m$ copies](SigmaPeonyPaper.lean#L386) of the first $k$ outputs jointly algebraically independent over $\mathbb Q$. A polynomial of bounded degree vanishing on an entire typical fibre could be selected as a function of the shared labels. [This would contradict independence](SigmaPeonyPaper.lean#L30).
4. On that refinement choose the uniform gain $\epsilon>0$ from Orchid, then $d$ with $d\epsilon>16$ and $k=d+2$. The finite list of shared constants for this prefix has some cost $\beta$. Choose $m$ larger than both $\beta$ and the size of the list. Each starting value costs at most $7$ since it is at most $W^7$. Thus $2(\beta+7m)<md\epsilon$. The [stopping argument](SigmaZinniaPaper.lean#L252) adds at most $md$ generators. Including the constants and starts, this puts all $mk$ independent outputs in a closure of fewer than $mk$ elements, a contradiction.
5. [Replace the generators](SigmaVioletPaper.lean#L136) by finitely many bounded observations. The [finite-dimensionality theorem](SigmaBoxSpan.lean) now supplies the common linear space.

## Verification

The eight new application files passed individual compilation and kernel replay with Lean 4.34.1 and 138 axiom reports. These proofs use OpenAI Math in the [pinned setup](README.md#reproduction). To rebuild the 916 library modules and 2,590 application modules and replay them, run

~~~sh
python3 -u check_zinnia.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
