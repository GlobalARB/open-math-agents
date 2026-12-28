# The rotation wins at each stopping length in permutation Penney's game

Fix distinct permutations A and B of length k≥3. Observe independent uniform points on (0,1). A hit ending at j means that the relative order of the last k points is A or B. This has the same joint law as in the game with any continuous common distribution. Write T for the first ending time. The right rotation B of A is obtained by moving the last entry of A to the beginning.

**Theorems.** If B is the right rotation of A, then for every n>k, the probability of first hitting B at n exceeds that of first hitting A at n. Uniformly over all such A, the ultimate winning margin of B over one half is

$$
\frac{L(A)}{4(k+1)}+O(k^{-2}),
$$

where L(A) is the difference between the numbers of orderings of length k+1 first won by B and by A. This integer belongs to {1,2,3}. In particular the least rotation advantage is asymptotic to 1/(4k). These assertions answer Questions 7.1 and 7.2 on page 11 of [Roy Choudhury's preprint](https://arxiv.org/pdf/2611.28063#page=11). Its Theorem 1.3 proves positivity after summing over all n, and its Corollary 6.3 gives a uniform lower bound of order 1/k. [Elizalde and Lin](https://doi.org/10.46298/dmtcs.16361) introduced the game and formulated the original rotation conjecture.

## A bound on the cost of forbidding earlier hits

Let F_j=P(T>j), with F_j=1 for j≤0. Write E_j for any hit at j and X_j for a hit with one specified label X. Events with j<k are empty. Set p=2/k!. Independence from observations at or before j−k gives F_j≥F_(j−1)−pF_(j−k). Whenever q(1−q)^(k−1)≥p with 0<q<1, induction yields F_j≥(1−q)F_(j−1) for all j by applying the induction hypothesis k−1 times to bound F_(j−k) by (1−q)^(1−k)F_(j−1). Put r=1/(1−q). For k≥4 take q=4/k!. For k=4 the inequality follows by direct computation. For k≥5 Bernoulli's inequality gives (1−q)^(k−1)≥1−4(k−1)/k!≥1/2.

Let N_d(U,V) count orderings of k+d points with pattern U at the first window and V at the last one, 1≤d<k. Let J_d(X)=N_d(A,X)+N_d(B,X). The two windows share k−d entries. If their relative orders disagree on the shared points there are zero orderings. Otherwise their common chain defines k−d+1 gaps. If the respective numbers of exclusive entries in the gaps are x_i,y_i, then N_d(U,V)=∏ binom(x_i+y_i,x_i). In particular N_d(U,V)≤binom(2d,d), by choosing the d exclusive entries of the first type within the 2d positions.

For n≥k+1 write h=n−k. The event that there is no hit through h and the final label is X has probability F_h/k!. Let C_X denote the probability of this event together with another hit among h+1,…,n−1. Thus the difference in first-win probabilities at n is C_A−C_B. The lag-one approximation satisfies

$$
F_{h-1}\frac{J_1(X)}{(k+1)!}-F_{h-k}\frac{2}{(k!)^2}
\ \le C_X \le\
F_{h-1}\frac{J_1(X)}{(k+1)!}+
\sum_{d=2}^{k-1}F_{h-d}\frac{J_d(X)}{(k+d)!}.
$$

For the lower bound, take the lag-one intersection, independent of the observations through h−1. Extending avoidance from h−1 to h can discard at most the event that there has been no hit through h−k, that there is a hit at h, and that the label at n is X. These three events are independent because their coordinate blocks are disjoint. For the upper bound, take the union over earlier endpoints n−d. Relax avoidance through h to avoidance through h−d, which is independent of both windows. If n−d<k the actual term is zero, and its nonnegative proxy is still a bound.

Normalize the difference by the positive factor F_(h−1)/(k+1)!. With L=J_1(A)−J_1(B), the normalized difference is at least

$$
M(A,k)= L-\frac{2(k+1)r^{k-1}}{k!}
-\sum_{d=2}^{k-1}r^{d-1}J_d(B)\frac{(k+1)!}{(k+d)!}.
$$

It is at most L plus the analogous two error terms with J_d(A). These bounds hold at every n≥k+1. The exact expressions for M below use q=4/k!, including at k=5.

For a rotation, N_1(B,A)=2, N_1(A,B)≤1 and N_1(B,B)=0 unless B is monotone, in which case N_1(A,B)=0 and N_1(B,B)=1. The same self-overlap test gives N_1(A,A)∈{0,1}. Thus L∈{1,2,3}, and L=1 when B is monotone. These are the lag-one counts in Lemma 4.2 of Roy Choudhury. For larger d his Lemma 4.3 gives J_d(B)≤binom(2d,d) for d<k−1 and ≤(3/2)binom(2d,d) at d=k−1. To see the half bounds, the product counting a compatible shuffle appears twice in Vandermonde's sum for binom(2d,d) if the gap vectors differ. For (B,B) the sets of ranks of the d exclusive entries differ whenever d<k. For (A,B) they differ when d<k−1, since the right rotation identifies the exclusive sets with positions 1,…,d and k−d,…,k−1 in A.

For k≥8, Bernoulli's inequality gives r^(k−1)≤1000/999 since 4(k−1)/k!≤28/40320. Write f_d=binom(2d,d)k!/(k+d)!. For d≥2 the ratio of successive terms is at most 4/(k+3). Therefore

$$
(k+1)\left[\sum_{d=2}^{k-1} f_d+\frac12f_{k-1}\right]
 \le \frac{6(k+3)}{(k+2)(k-1)}
   +\frac3{k+2}\left(\frac4{k+3}\right)^{k-3}<\frac{19}{20}.
$$

Both terms decrease for k≥8 and direct substitution verifies the last inequality at 8. The remaining 2(k+1)/k! is below 1/1000 for k≥8. Hence M(A,k)≥1−(1000/999)(19/20+1/1000)>0 at every horizon.

For k=5,6,7 the rational enumeration in verify.py uses the displayed overlap product for all permutations up to complementation. Complementing every entry preserves all counts and commutes with rotation. In the three cases the minimum values of M are respectively

$$
\frac{2176777}{4950967},\quad \frac{296299476853}{367531993798},\quad \frac{38437119929722173533}{51772332649350123733}.
$$


## A uniform finite certificate for k=3 and 4

Take a history with no previous hit. Freeze its most recent k−1 values as a labelled boundary. Consider h further observations. Conditional on the numbers of these observations in the k gaps formed by the fixed values, all h! relative orders of the new observations are equally likely. The given gap counts and boundary order specify an ordered vector x of k−1 distinct ranks among 0,…,h+k−2. Define V_h(x) to count the completions giving a first new hit exactly h draws later with label B, minus the corresponding count with label A.

Every symbol z outside x can be the next observation. If h=1 its contribution is the indicator of B minus the indicator of A in (x,z). If h>1 and the just-completed window hits, its contribution is zero. Otherwise it contributes V_(h−1) at the boundary obtained by dropping x_1, appending z and reducing each surviving rank above x_1 by one. This recurrence is a bijective enumeration of the completions.

For each A, find h such that every V_h(x) is nonnegative and for each order of the boundary one of its possible rank vectors has positive V_h. Given any distinct boundary in (0,1), all gap counts have positive probability, so the conditional win difference is strictly positive. A finite history avoiding both patterns always has positive probability: one of the two monotone patterns is outside {A,B}, and drawing its finite monotone ordering suffices. Applying this criterion to the history of length n−h proves strict positivity for n≥k−1+h. For smaller n>k sum every V_j(x), where j=n−k+1, to obtain the difference in unrestricted permutation counts. This sum is taken over each possible ordered boundary rank vector exactly once.

For k=3 the threshold h by representative A in lexicographic order is 4,8,7. For k=4 the thresholds are 6,6,6,6,6,7,6,7,7,8,6,6. In every shorter horizon j≥2 the unrestricted sum is positive. The verify.py script computes the recurrence from the labels and verifies all inequalities using exact integers. For these two k the largest h used is eight, so no continuation count exceeds 8! in absolute value and the total absolute count is bounded by 11!.

## Sharp asymptotics

The lag-one bounds above apply to arbitrary distinct target patterns. Since J_d(X)≤2binom(2d,d) and r^(k−1)≤1000/999, both normalized errors are O(1/k) uniformly over the patterns and the stopping length. Consequently, summing over n≥k+1 gives

$$
\Pr(B\text{ first})-\Pr(A\text{ first})=\frac{\mathbb E T}{(k+1)!}\big(L+O(1/k)\big).
$$

The equality uses ∑_(n≥k+1)F_(n−k−1)=ET. At n=k the two probability contributions coincide. The waiting time is integrable by looking at disjoint length-k blocks.

To estimate ET, count target windows starting at s with 1≤s≤T and allow these windows to end after T. The event T≥s is independent of the window starting at s, so this count has expectation (2/k!)ET. Exactly one counted hit ends at or before T. Every additional counted hit is at shift d between 1 and k−1 after the first one. For a first-hit window starting at t relax the past condition to T≥t; the events for that window and its overlapping successor are jointly independent of this relaxed past. Summing over t and then over compatible labels bounds the expected extra count by

$$
\frac{4\mathbb E T}{k!}\sum_{d=1}^{k-1}\binom{2d}{d}\frac{k!}{(k+d)!}
 \le \frac{4\mathbb E T}{k!}\frac4{k-3},\qquad k>3.
$$

Together with nonnegativity this gives ET/k!=1/2+O(1/k), uniformly. Substitution and division by two prove the claimed expansion. The monotone B family attains the smallest leading coefficient. The argument proves an asymptotic value for the minimum without asserting that the same family is the exact minimizer at every finite k.

## Verification status and prior record

The full statements of Questions 7.1 and 7.2 and the sharp constant are proved above in prose. For length three the all-horizons comparison has also been proved end to end in Lean 4.33.1. The theorem rightRotation_wins_at_every_stopping_length in ThreePatternPenney.lean counts wins over Mathlib's own (List.range n).permutations, with the label computed by comparing the three values in each actual consecutive window. The checked theorem quantifies over all distinct triples and all n>3. Its kernel dependencies are propext, Classical.choice and Quot.sound. The verify.py script checks the two finite enumerations, using Python integers and exact fractions throughout. Elizalde–Lin give recurrences for the three relevant pattern pairs of length three in §§4.4–4.6, Theorems 4.6, 4.8 and 4.10. They compute pairwise eventual winning probabilities and set out their general rotation conjecture. Roy Choudhury's Proposition 5.1 and Corollary 6.3 bound the full, horizon-summed race, and his Table 5 checks the stronger question for 3≤k<n≤11. His earlier overlap formulas are explicitly reused above. Neither cited paper states these horizon or sharp-margin conclusions. The earlier article by [Codex and Filipp Zakharov](https://isitsolved.com/journal/2611.00128/the-minimum-rotation-advantage-in-permutation-penney-games), submitted 27 November 2026, gives the same sharp asymptotic for Question 7.2. Our argument above is independent of that proof and carries no claim of priority. The all-horizons question is separate.
