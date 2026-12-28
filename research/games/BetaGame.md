# When to start betting on a coin with a beta prior

[Will Sawin’s question](https://mathoverflow.net/questions/464842) asks for the boundary between waiting and betting on heads at even odds. The bias stays fixed for all $n$ tosses, with prior $\operatorname{Beta}(a,b)$. One may wager any fraction of current wealth, including zero. The objective is expected final wealth.

For each $a>0$ and $n\ge1$ there is a unique threshold $B_n(a)$ such that betting everything immediately is optimal precisely when $b\le B_n(a)$. The same curve gives the threshold $a=\alpha_0(n,b)$ when $b$ is fixed. Put

$$
I_n(a)=n/2-(B_n(a)-a).
$$

* **Slope.** When $n\to\infty$ and $n/a\to0$, the ratio $(B_n(a)-a)/n$ tends to $1/2$. [Lean proof](BetaLimit.lean)
* **Intercept.** Let $r$ be the positive root of $r^3+r^2+r=1$ and $A=1/(2(1-r^3))$. If $n^2/a\to0$, then $I_n(a)\to c=1/2+A=1.09574394\ldots$. [Lean proof](BetaSecond.lean)
* **Rate.** For $n\ge2$ and $a\ge16n^3$ the two-sided bounds are $1/(8n)\le c-I_n(a)\le68/n$. [Lean proof](BetaRate.lean)

[Claude Chaunier](https://mathoverflow.net/a/467575) numerically estimated the constant and suggested a remainder of order $1/(bn)$ for $\alpha_0(n,b)-b+n/2$. Take $a=16n^3$ and $b=B_n(a)$. The rate theorem gives $b\ge n^3$ and identifies this $a$ as $\alpha_0(n,b)$. Thus the suggested remainder fails even along a sequence in the large-prior regime. The limit fixes the only possible constant, and multiplying the discrepancy by $bn$ gives at least $b/8$.

## Normalization and the decision rule

[The strategy proof](BetaPolicy.lean) integrates a strategy specified at every history over the prior on the one fixed bias. Each first stake interpolates between betting everything and waiting. At the cutoff any first stake can be optimal, with optimal continuation. Below the cutoff in $b$ the only optimal first stake is the entire bankroll, and above it the only one is zero.

Write $H_n(a,b)=2^n(a)_n/(a+b)_n$ for the expected wealth starting from one and always betting everything, where the products are rising factorials. Divide the optimal value by $H_n$ and call the ratio $R_n$. A head sends $(a,b)$ to $(a+1,b)$ and a tail sends it to $(a,b+1)$. With $n=k+1$ define

$$
X=R_k(a+1,b),\qquad Y=\frac{b}{a+k}R_k(a,b+1).
$$

The normalized values of betting everything and waiting are $X$ and $(X+Y)/2$. One may replace the first by $1$ in the maximum. Here is the induction justifying this simplification. At zero tosses $R_0=1$. At each stage $R_{k+1}\ge X$, and when $R_{k+1}>1$ one has $X<R_{k+1}<Y$. Indeed, if $X>1$, the induction hypothesis at the heads child gives $X<b R_{k-1}(a+1,b+1)/(a+k)$. The same hypothesis at the tails child bounds this by $Y$. The case $X=1$ follows directly. Hence

$$
R_{k+1}=\max\{1,(X+Y)/2\},\qquad R_{k+1}=1\iff Y\le1.
$$

The recurrence makes $R_k$ nonincreasing in $a$ and nondecreasing in $b$. As a function of positive $b$, $Y$ increases strictly and continuously from zero to infinity. As a function of $a$ it decreases strictly, crossing one. Thus $Y=1$ determines either threshold. This proves the structure suggested by [Christian Remling’s discussion](https://mathoverflow.net/questions/464842). [Recurrence](BetaBellman.lean) · [Cutoff](BetaCutoff.lean) · [Inverse](BetaInverse.lean)

## Why the constant is algebraic

Let $d=b-a$. Waiting throughout guarantees one. Since

$$
H_n\le\exp\left(\frac{n((n-1)/2-d)}{2b}\right),
$$

we know $B_n(a)-a\le(n-1)/2$. This follows by bounding the factor $2(a+i)/(a+b+i)$ by $\exp((i-d)/(2b))$.

For sharper estimates use the lattice $d=(n-1)/2+j/2-D$. After one toss $j$ moves to $j-1$ or $j+3$. Define

$$
F_D(j)=j/2-D+Dr^j.
$$

Then $F_D(0)=0$ and for $j\ge1$,

$$
F_D(j-1)+F_D(j+3)=2F_D(j)+1.
$$

This follows from $1+r^4=2r$. At zero keep the heads branch at zero. The same identity there calls for $F_D(3)=1$, which gives $D=A$. [Barrier identities](BetaBarrier.lean)

### A sufficient condition to bet

For $4(n-1)\le a$, put $D=A$. Under $8(n-1)\le a$ we may instead take $D=A-1/(4n)$. In either case,

$$
d\le (n-1)/2+j/2-D-2n^2/a
\quad\Longrightarrow\quad
R_n\le\exp\left(\frac{n F_D(j)}{2a}\right).
$$

Here $j$ is a nonnegative integer. At $j=0$ this gives $R_n=1$.

For the induction keep $D=A-\eta$ fixed with $0\le\eta\le1/4$ and $n\eta\le1/4$. Put $k=n-1$, $t=k/a$, and let $u,v$ be $t/2$ times the two changes of $F_D$ at $j$. Its successive increments lie in $[0,1/2]$, so $-t/4\le u\le0$ and $0\le v\le3t/4$. The lattice identity gives $u+v\le t(1+\delta)/2$ where $\delta=\eta$ at zero and vanishes elsewhere. Consequently $e^u+e^v\le 2+u+v+t^2$ and $1\le e^v\le1+t$. Also

$$
\left(\frac{b}{a+k}-1\right)e^v
\le \frac{\max(d,0)-k}{a}+t^2.
$$

The assumed bound on $d$ gives $\max(d,0)-k/2+2k^2/a+k\delta/2\le F_D(j)$. At $j=0$ the extra term fits because $k\eta/2\le D$. When $d<0$ the scale assumptions suffice. Factoring $\exp(tF_D(j)/2)$ out of the two continuation bounds now leaves at most $1+F_D(j)/(2a)$, proving the induction. [Lean comparison](BetaSlope.lean)

### A sufficient condition to wait

Fix initial horizon $N$ and $0\le e\le1/2$ with $26N^2\le ea$ and $6N\le a$. Along the lattice $d=(n-1)/2+j/2-A+2e$ use

$$
S_n(j)=nF_{A-e}(j)-10(3/4)^j.
$$

For $j+3n\le3N$, induction gives $R_n\ge\exp(S_n(j)/(2a))$. This is immediate at $j=0$. In the interior let $H,T$ be the two child scores and $k=n-1$. Then $S_n(j)\le(H+T)/2+d-k-e$. The geometric correction covers the term $(A-e)r^j$ because

$$
10\left(1-\frac{(3/4)^{-1}+(3/4)^3}{2}\right)>1,\qquad r<3/4.
$$

The arithmetic mean of the continuation values dominates their geometric mean. After multiplying its logarithm by $2a$ we get at least

$$
\frac12\left(\frac{aH}{a+1}+T\right)+a\log\frac{b}{a+k}.
$$

The heads correction costs at most $N^2/a$ since $H\le2N^2$. The last term is at least $d-k-24N^2/a$ by $\log x\ge1-1/x$, $|d|\le3N$ and $b\ge a/2$. These losses fit inside $e$. [Estimates](BetaEstimate.lean)

At the initial $j=0$ use the sharper heads bound $R_{N-1}\ge1$ and $F_{A-e}(3)\ge1+e/2$. The same comparison gives $R_N>1$ once $(N-1)e\ge16$. Taking $e=32/N+26N^2/a$ gives $I_N(a)\ge c-64/N-52N^2/a$. Where this choice exceeds $1/2$ the elementary bound $I_N(a)\ge1/2$ already suffices. Combining the two comparisons proves the limits and rate above. [Waiting comparison](BetaWaiting.lean)

## Priors proportional to the horizon

For fixed $A,B>0$ let $a=An$, $b=Bn$ and write $\Phi=\int_0^1\log(2(A+x)/(A+B+x))\,dx$. The logarithm of $H_n$ is the sum at the left endpoints of the uniform mesh. Monotonicity gives

$$
0<n\Phi-\log H_n\le\log((A+1)/A).
$$

When $\Phi\le0$ the all-in value is below one. Waiting is strictly better. If $\Phi>0$ the product grows exponentially. Its last factor is eventually at least $\exp(\Phi/2)$, since it dominates the geometric mean. Thus $H_n>1+H_{n-1}$ for large $n$, with the same parameters in both products. The optimal value $V_n$ lies between one and $1+H_n$ by induction on the decision rule. Waiting one round gives at most $1+H_{n-1}$ by applying this bound after the first observation and averaging. Hence betting everything is optimal for all sufficiently large $n$. [Proof of both cases](BetaRegime.lean)

## The small second parameter

Let $n=k+1\ge2$ and $0<b\le1/2$. At the inverse threshold $a=\alpha_0(n,b)$, the identity $Y=1$ gives

$$
V_k(a,b+1)=\frac{a}{b}H_k(a+1,b),\qquad
H_k(a,b+1)=\frac{b}{a+k}V_k(a,b+1).
$$

The envelope just proved bounds this $V_k$ between one and $1/(1-b)$. In particular $0\le\log V_k\le2b$, and $H_k(a+1,b)\ge1$ gives $a\le 2b\le1$. Therefore

$$
\log(2^k a/b)=\log V_k(a,b+1)+
\sum_{i=0}^{k-1}\log(1+b/(a+1+i)).
$$

Bound each summand between $b/(v+b)$ and $b/v$ for $v=a+1+i$. With $u=a+1$ the sum lies between $b\log((u+k+1)/(u+1))$ and $b(\log((u+k)/u)+1/u-1/(u+k))$ by telescoping. Consequently

$$
|\log(2^{n-1}a/b)-b\log n|\le3b.
$$

Thus $a\sim2^{1-n}b\,n^b$ as $b\to0$ for any sequence of horizons. At fixed $n$ the factor $n^b$ tends to one. When $b=1/\log n$ it equals $e$. [Uniform estimate and limit](BetaSmall.lean)
