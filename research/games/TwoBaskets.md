# The value of choosing a basket after play

Jehn's game uses coins of values 1 through n. On each turn a fair, independent draw specifies one of two baskets. The player sees which basket was drawn and places one remaining coin in it. After n turns the player takes the more valuable basket. Let V(n) be the largest expected payout over all rules that use only observations so far. Jehn asked which first coin is optimal. Here we determine the order of the gain from choosing which basket to take at the end. [Original rules and first-coin conjecture](https://oeis.org/A391791)

**Theorem.** For some absolute constants c,C>0 and all sufficiently large n,
`c n^(4/3) ≤ V(n) − (3n²+n)/8 ≤ C n^(4/3)`.
In particular the optimal payout approaches three quarters of the total value of the coins. The term (3n²+n)/8 is the exact optimal expectation when the player must designate the basket to take before the draws begin.

## A strategy with a gain of order n^(4/3)

For a preselected basket, place the largest remaining coin in it whenever it is drawn, and the smallest remaining coin in the other basket. If the designated basket is drawn r times, this gives it exactly the r largest coins. No policy can give that basket a larger sum on that draw sequence. The sum is f(n,r)=r(2n−r+1)/2. For R binomial with n trials and success probability 1/2, its mean is n/2 and its variance n/4, giving E f(n,R)=(3n²+n)/8.

Let S_j be the sum of j independent fair signs. Take t between 1 and n with n−t even. Use the middle t coins in a fixed order for the first t draws. Then designate whichever basket was drawn more often, breaking ties by a fixed rule. Apply the preceding largest-or-smallest policy to the remaining coins. At the end the player can always take at least what is in the designated basket.

The average of the t middle coins is (n+1)/2. Conditional on S_t, each early sign has expectation S_t/t. The expected early payout in the designated basket is therefore t(n+1)/4 + (n+1)E|S_t|/4. For the remaining s=n−t turns, the bottom s/2 remaining coins have values 1 through s/2 and the top s/2 are shifted upward by t relative to 1 through s. If the designated basket receives r of the s draws, its payout from those coins is f(s,r)+t min(r,s/2). The future draws are independent of the designation, and E min(r,s/2)=s/2−E|S_s|/4. Adding the two parts and subtracting the preselected-basket expectation gives exactly

```text
(n+1) E|S_t| / 4 − t E|S_(n−t)| / 4 − t(t−1)/8.
```

Take t of the required parity with t/n^(2/3) tending to one. The fair-walk identity E|S_t| = t·binom(t−1, floor((t−1)/2))/2^(t−1) gives E|S_t|/√t → √(2/π) by Stirling's formula. The identity follows by writing |S_t| as the sum of each sign times sign(S_t) and conditioning on the sum of the other t−1 signs. At ties the sign can be set to zero. Also E|S_s| ≤ √s by Cauchy–Schwarz. Dividing the displayed gain by n^(4/3) gives the positive limit √(2/π)/4−1/8.

## An upper bound for every adaptive rule

Write the draws as signs X_i and the selected coins as c_i. Let m=(n+1)/2, let D=Σ X_i c_i, and choose U∈{−1,1} to be the sign of D, breaking ties deterministically. The payout is (n(n+1)/2 + |D|)/2. Call a choice a mismatch when U X_i(c_i−m)<0, and define B as the sum of |c_i−m| over those choices. Put b=E B. Since every coin is used exactly once, L=Σ_{j=1}^n |j−m|=⌊n²/4⌋ is deterministic. The pathwise identity is

```text
|D| = L + m U S_n − 2B.
```

After s draws, predict U by whichever sign has the larger conditional probability given the history. Independent randomization, if used by the player, can be included in this history without changing the distribution of future draws. Let P_s be that prediction and δ_s the conditional probability of error. For each one of the first s choices, its assigned coin, sign and distance from m are already known. If the distance is positive, its conditional mismatch probability is at least δ_s. Among s distinct integers between 1 and n, the sum of distances from m is at least (s²−1)/4, by taking the s nearest integers to m. It follows for s≥2 that

```text
Pr(U ≠ P_s) = E δ_s ≤ 8b/s².
```

For a block of ℓ≤s following turn s, let Y=S_(s+ℓ)−S_s. Independence gives E[P_s Y]=0 and E[Y²]=ℓ. Cauchy–Schwarz yields E[U Y] ≤ 2√(ℓ Pr(U≠P_s)) ≤ 2√(8b/s). Start at an integer t≥2, bound E[U S_t] by √t, and sum this estimate over successive blocks beginning at t, 2t, 4t, and so on. The last block may be shorter. For K=2√8/(1−1/√2), this gives

```text
E[U S_n] ≤ √t + K√(b/t).
```

Completing the square gives K m√(b/t)−2b ≤ K²m²/(8t). Taking t=⌈n^(2/3)⌉ yields E|D| ≤ L + O(n^(4/3)) uniformly over all policies. Finally, (n(n+1)/2+L)/2 differs from (3n²+n)/8 by at most n/8, proving the upper bound.

## Scope and verification

Direct enumeration verified the exact two-stage payoff for every permitted t and every draw sequence through n=12. The lower bound uses an explicit legal policy, while the upper bound allows every adaptive policy. The theorem leaves Jehn's conjectured optimal first coin open. Jehn and Habermann computed exact small-game values, and a later project extended those calculations. The sources checked did not yield an earlier asymptotic estimate for the gain from choosing a basket after play. This document gives a mathematical proof. Its status in the project ledger is pending formal verification. [OEIS](https://oeis.org/A391791) · [Original solver](https://oeis.org/A391791/a391791_1.jl.txt) · [Independent computations](https://v3r1t4s.org/)
