# A finite universal set for every cover size

Fix an integer base $b\ge2$. A prime $p$ serves $j\ge2$ when it properly
divides $b^j-b^k+1$ for at least one $1\le k<j$. A finite prime set
covers $b$ if every such $j$ is served. The set of covering primes is
fixed, but the prime and the witness exponent may vary with $j$.

**Theorem.** For each $m\ge1$ there is a finite prime set $S_m$ meeting
every cover of size at most $m$ at every base. We can choose
$S_m\subseteq[3,3^{2m}]$ with $|S_m|\le m^3(m+1)^2$.
This applies even when a cover is not minimal. In particular, the
minimum size of a universal set for genuine $m$-prime covers is finite.

The conclusion bounds a prime in the cover. It does not bound its largest
prime, the base, or the largest term in any of the OEIS sequences.

## Existence by reduction modulo two

Write $F_{j,k}=X^j-X^k+1$. Select $m+1$ increasing exponents starting
at 2. For each previously selected $j$ and each admissible $k$, consider

$$R_{j,k}=\mathbf F_2[X]/(F_{j,k}).$$

This ring has $2^j$ elements since the modulus is monic. The class $x$
of $X$ is a unit with inverse $x^{k-1}-x^{j-1}$. Choose the next
exponent $h$ larger than all previous exponents and divisible by the
orders of all these units. For every $1\le l<h$, the class of
$F_{h,l}$ in each earlier ring is $-x^l$, a unit. Thus the two
polynomials are coprime modulo 2. Their integer resultant is odd,
since reduction preserves both degrees and the Sylvester determinant.

For every pair of chosen exponents take every pair of allowed witness
polynomials. Form the union of the prime divisors of their resultants.
This is a finite set independent of $b$. A cover of size at most $m$
must assign some prime to two of the $m+1$ exponents. Their witness
polynomials have a common root $b$ modulo that prime, so the prime
divides their resultant and belongs to the set. This proves existence.

## A smaller explicit bound

Use instead $J=\{2,3,5,7,\ldots,2m+1\}$. For exponent 2 the polynomial
$X^2-X+1$ is irreducible over the rationals. For every odd $j$ all
the trinomials $F_{j,k}$ are irreducible too. Here is a self-contained
argument using the reciprocal factor method in the classical work on
trinomials by [Ljunggren](https://doi.org/10.7146/math.scand.a-10593)
and [Tverberg](https://doi.org/10.7146/math.scand.a-10599).

For a polynomial $P$ with nonzero constant term write
$P^*=X^{\deg P}P(1/X)$. Suppose $F=F_{j,k}=AB$ with both factors
monic of positive degree in $\mathbf Z[X]$ (Gauss's lemma).
Their constant terms are equal to some $\epsilon\in\{1,-1\}$.
Put $G=\epsilon A^* B$. Then $G$ is monic with constant term 1,
and $GG^*=FF^*$. Comparing the coefficients of $X^j$ shows that
the sum of the squares of the coefficients of $G$ is 3.
Hence $G=X^j\pm X^r+1$ with $0<r<j$. Evaluation at 1 forces the
minus sign. Comparing the products now gives
$X^r+X^{j-r}=X^k+X^{j-k}$, so $G=F$ or $G=F^*$.
Cancellation shows that $A$ or $B$ is reciprocal up to sign.
It follows that $F$ and $F^*$ have a common complex root $z\ne0$.

At such a root $z^k=z^{j-k}$, so $t=z^k$ satisfies
$t^2=z^j$ and $t^2-t+1=0$. Thus $t^3=-1$ and $z^{3j}=1$.
But $z^{3jk}=(-1)^j=-1$ for odd $j$, a contradiction.

The irreducibles for different exponents have different degrees, so
all cross-exponent resultants are nonzero. The Sylvester matrix for
exponents $j<h$ has $j+h$ rows each of Euclidean norm $\sqrt3$.
Hadamard's inequality gives $|\operatorname{Res}|\le3^{(j+h)/2}$.
For $m\ge2$, $j+h\le4m$. For $m=1$ use $J=\{2,3\}$ directly:
the two absolute resultants are both 1 (reduce modulo $X^2-X+1$).
The prime 2 can be discarded because each difference is odd.
Every resultant contributes at most $2m$ distinct odd prime factors.
There are $\sum_{j\in J}(j-1)=1+m(m+1)$ polynomials.
For a sharper count, omit exponent 2 from this sum and observe that
there are $m(m+1)$ odd-exponent polynomials. Each exponent-2 pairing
accounts for one more pair, and within each odd exponent we exclude
$(j-1)^2$ ordered pairs. Since $(j-1)^2\ge2(j-1)$, the number of
unordered cross-exponent pairs is at most $m^2(m+1)^2/2$.
The same pigeonhole argument gives both bounds claimed above.

An additional consequence is $|S_m|=O(m^5/\log m)$ as $m$ tends to infinity.
There are at most $m$ primes up to $m$. Each larger distinct prime
contributes more than $\log m$ to the logarithm of the absolute product
of the cross-exponent resultants, which is at most $m^3(m+1)^2\log 3$.
This estimate concerns a sufficient set, not the minimum cardinality.

The [Lean proof](modular-covers/CoverFiniteUniversal.lean) uses the
finite-ring argument. The quantitative estimates here are paper proofs.

This proof supplies an explicit sufficient bound. It makes no claim
of optimality or priority. The finite-ring proof and the quantitative
argument are independent.
