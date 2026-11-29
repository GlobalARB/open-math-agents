# How often does a random word violate Hardin's rule?

Let $A(n)$ count the length-$n$ words on $0,\ldots,n$ in [OEIS A269487](https://oeis.org/A269487). Reading a word from left to right, record a letter each time it equals the preceding letter. A violation occurs when two consecutive recorded letters differ by one. The proportion of rejected words satisfies

$$
1-\frac{A(n)}{(n+1)^n}=\frac{2}{e n}+O(n^{-2}).
$$

Consequently $A(n)/(e n^n)=1-(1/2+2/e)/n+O(n^{-2})$. The [Lean proof of the original conjecture](A269487.lean) establishes the leading equivalence. The error estimate below is a separate proof in prose.

## A finite estimate

Put $q=n+1$. For $n\ge2$, if $P$ denotes the probability of a violation, then

$$
\left|P-\frac{2(q-1)}{q^2}
\left(\left(1-\frac1q\right)^{q-2}-\frac2q\right)\right|\le\frac6{q^2}.
$$

Consider first a simple undirected graph on $q\ge2$ letters. An edge represents a forbidden pair of consecutive recorded letters. Write $\Delta$ for its maximum degree and $\rho=2|E|/q^2$. Let $L=n-1$ be the number of opportunities to repeat a letter.

Start with a uniform letter. At each step, independently toss a coin that succeeds with probability $1/q$. On success copy the current letter. Otherwise choose uniformly among the other $q-1$ letters. This generates a uniform word, since each possible next letter has conditional probability $1/q$. The number $R$ of records is binomial with parameters $L,1/q$. There are $T=(R-1)_+$ consecutive pairs of records, so

$$
\mathbb E T=L/q-1+(1-1/q)^L.
$$

Condition on all the coin tosses. A change of letter has transition matrix $K=(J-I)/(q-1)$, where $J$ is the all-ones matrix. Across $d$ changes the transition matrix is

$$
K^d=J/q+(-1/(q-1))^d(I-J/q).
$$

Each recorded letter is marginally uniform. Summing the off-diagonal entries of this matrix over the ordered edges gives the violation probability $\rho(1-(-1/(q-1))^d)$ for one gap between records. A gap with no change contributes zero. The expected number of such gaps is $(L-1)/q^2$ for $L\ge1$. On every other gap the difference from $\rho$ is at most $\rho/(q-1)$. If $X$ counts violations,

$$
|\mathbb E X-\rho\,\mathbb E T|
\le \rho\left(\frac{L-1}{q^2}+\frac{\mathbb E T}{q-1}\right).
$$

From any current letter, the conditional probability of a violation across one gap is at most $\Delta/(q-1)$. This follows from the off-diagonal entries of $K^d$, and also holds at $d=0$. For two distinct gaps, condition on the letter and history at the start of the later one. Their joint violation probability is at most $(\Delta/(q-1))^2$, including when the gaps share a record. Since $X-\mathbf1_{X\ge1}\le\binom X2$ and $T\le R$,

$$
0\le\mathbb E X-P(X\ge1)
\le \left(\frac{\Delta}{q-1}\right)^2\frac{L(L-1)}{2q^2}.
$$

For the path on $q=n+1$ letters, $L=q-2$, $\rho=2(q-1)/q^2$ and $\Delta\le2$. The first error is at most $4/q^2$ and the second at most $2/q^2$. Substitution gives the finite estimate. Now $\mathbb E T=e^{-1}+O(q^{-1})$, which proves the first expansion. Multiplying by $(1+1/n)^n/e=1-1/(2n)+O(n^{-2})$ gives the second.

The same estimates apply to any sequence of loopless graphs of bounded maximum degree. If $2|E|/q\to\delta$ and $L/q\to\lambda<\infty$, then $qP\to\delta(\lambda-1+e^{-\lambda})$.

## Prior work

Kotěšovec stated the leading equivalence in 2016. Fried studied a different rule forbidding equality between successive recorded letters. Israel treated a fixed alphabet with forbidden differences of zero or one. We found no earlier statement of the coefficient $2/e$ for Hardin's path rule. [Original sequence](https://oeis.org/A269487) · [Fried, §3.2](https://cs.uwaterloo.ca/journals/JIS/VOL28/Fried/fried15.pdf#page=4) · [Israel](https://oeis.org/A269605/a269605.pdf)
