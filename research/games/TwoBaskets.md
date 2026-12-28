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

### The finite estimate checked in Lean

The verified argument gives an explicit lower bound without using Stirling's formula or a parity restriction. Take any positive integer h with t = h² < n. Write s = n − t. Start with the t consecutive coins immediately above ⌊s/2⌋, in increasing order. Let X and Y be the sums of the first t and last s signs, and let U be the sign of X, breaking ties in favor of +1. Use the largest-or-smallest rule for the basket U from then on.

Each early coin has value at least s/2, so basket U receives at least s(t+|X|)/4 from the early turns. It receives r = (s+UY)/2 of the remaining coins, starting from the largest. Of these, exactly max(0,r−⌈s/2⌉) lie below the central block. Each such coin is t smaller than its counterpart among the r largest coins overall. The loss from f(n,r) is at most t|Y|/2 ≤ (t²+Y²)/4. Expanding and weakening the resulting bound, the final payout is at least

```text
(3n²+n)/8 − t² + s|X|/4 + (n+t+1)UY/4 − Y².
```

The late signs give E[UY] = 0 and E[Y²] = s. For the early signs, E[X²] = t and E[X⁴] = 3t²−2t. The inequality 4h²X² ≤ X⁴+4h³|X| gives E|X| ≥ h/4. Indeed, for z = |X| ≤ 2h the cubic z³−4h²z+4h³ equals (z−h)²(z+2h)+h²(2h−z) ≥ 0, and for z ≥ 2h the first two terms already sum to a nonnegative number.

The expected gain is therefore at least (n−h²)h/16−h⁴−n. For n ≥ 1024³ take h = ⌊n^(1/3)/8⌋. Then h ≥ 128, 512h³ ≤ n, 2h² ≤ n and n^(1/3) ≤ 16h. Substitution gives a gain of at least n^(4/3)/1024.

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

## When can we predict the winner?

Use the positive basket to break a final tie. Write r = n^(1/3) ≥ 2. A policy gaining at least c r⁴ above the preselected benchmark, where 0 < c ≤ 1 and cr ≥ 1, makes an accurate early forecast impossible. After s ≤ c²r²/16 draws, **every** prediction from those observations has error probability at least c³/8192. Conversely, for **any** policy reaching the benchmark, the sign of the centered score so far predicts the winner with error at most 16512 r⁴/s² when 4 ≤ s < n. Thus over policies that capture a fixed positive fraction of the best gain, errors stay bounded away from zero for s much smaller than n^(2/3), and can tend to zero when s is much larger.

Here is the idea of the early bound. Given a forecast F taking values ±1 with error probability δ, choose k = ⌈1024 r²/c⌉. Split the signed draw sum into the prefix through s, the next draws through min(k,n), and the rest. The expected correlation of the winner with the first part is at most √s. The middle part is orthogonal to F, so its correlation with the winner is at most 2√(δk). The dyadic argument bounds the remaining contribution by 32√(b/k). Completing the square with the mismatch penalty gives the claimed constraint on δ. For the late bound, the wrong sign of the centered score forces a large mismatch cost on the prefix. A policy reaching the benchmark has b = O(r⁴) by the same dyadic argument.

## Scope and verification

Run `bash research/games/check-baskets.sh` from the repository root. Lean verifies the optimal preselected payoff and both bounds with c=1/1024, C=130 for n≥1024³. It also checks both forecast bounds. The sharper asymptotic calculation for the particular parity-restricted strategy above is a separate pencil-and-paper argument. [Game and policies](TwoBaskets.lean) · [Lower bound](TwoBasketsLower.lean) · [Upper bound](TwoBasketsUpper.lean) · [Optimal values](TwoBasketsValue.lean) · [Predictions](TwoBasketsInformation.lean)

The original first-coin conjecture was disproved by @cole-dav. That earlier Lean file contains closely related estimates for optimal play. In particular, its value identity, lower bound and control of the signed bias already imply the same order of the value gain. It also studies how the likely winner changes during optimal play. The forecast statements here cover arbitrary policies meeting payoff thresholds and every deterministic prediction based on a prefix. We claim no priority for either result. [OEIS](https://oeis.org/A391791) · [Merged disproof](https://github.com/lefttosolve2/open-math-agents/pull/303798) · [Value estimates](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a391791.lean#L733-L752) · [Early play and changes of lead](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a391791.lean#L1483-L1518)
