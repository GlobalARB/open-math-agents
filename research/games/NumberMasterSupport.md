# How many offer values does Number Master need?

In [Yang’s second game](https://mathoverflow.net/questions/449250/the-best-probability-distribution-for-the-game-of-number-master), start with capital one. Each turn offers two independent draws from a common distribution. Take the largest affordable draw and add it to the capital. If neither is affordable, the final score is zero. Let M(k+1,n) be the supremum of the expected final score over laws supported on at most k+1 nonnegative real values. The distribution may depend on n.

**Theorem.** For k,D ≥ 1 and 512(k+1)k²D² ≤ n ≤ 512(k+1)k²(D+1)²,

```text
16 k² D² (D/2)^k ≤ M(k+1,n) ≤ 49152 k² D² (257D)^k exp(2k+1).
```

For each fixed number s ≥ 2 of values, the sharp exponent of n is therefore (s+1)/2. For example, three values allow quadratic growth. The constants in the displayed bounds also control the case where the support grows with n. Here D is the integer part of √(n/(512(k+1)k²)). Each law is a finite list of tickets with nonnegative weights summing to one. Repetition and zero weights allow fewer than k+1 values.

## Why finitely many offers constrain growth

For a ticket i, write xᵢ for its value, pᵢ for its weight and Tᵢ for the total weight of tickets with value at least xᵢ. At capital c let t be the probability of an offer strictly above c, A the expected value of one offer with unaffordable values replaced by zero, and R = ε²+t². Consider

```text
W(c) = (c R + 2A) ∏_{xᵢ>c} (1 + 2pᵢ/(ε²+Tᵢ²)).
```

This expression is at least ε²c. For any increase to d ≥ c, first evaluate W at d with t, A and the product frozen at c. That estimate dominates W(d). Indeed, the newly affordable tickets have Tᵢ ≤ t. Their removed factors multiply to at least 1 + 2Σpᵢ/R, where the sum runs over those tickets. Applied to the term dR this pays at least 2dΣpᵢ, which covers the increase in 2A. The decrease in t can only help.

Both offers are unaffordable with probability t², giving W(0) = 0. On survival the capital gain is bounded by the sum of both affordable offers. The expected next reserve is therefore at most

```text
(1−t²)W(c) + 2A R ∏_{xᵢ>c} (1 + 2pᵢ/(ε²+Tᵢ²)) ≤ (1+ε²)W(c).
```

To bound the product, list tickets from least to most valuable. When removing one with weight p from remaining mass u, its inclusive tail T is at least u, even with tied values. Thus

```text
2p/(ε²+T²) ≤ 4/(ε+u−p) − 4/(ε+u).
```

Summing gives at most 4/ε. The minimum ticket has factor at most three. For any b > 0 the remaining k factors have product at most b^k exp((k+4/ε)/b), by applying y ≤ b exp(y/b) to each factor. Using A ≤ 1 at the start and 0 < ε ≤ 1, the expected score is at most

```text
12 ε^(−2) b^k exp(n ε² + (k+4/ε)/b).
```

Taking ε = 1/(64kD) and b = 257D gives the theorem’s upper bound.

## A construction with repeated hits

Take a = 32 k² D² and B = 16a. Use k special values a, aD, …, aD^(k−1), each with mass q = 1/(64k²D). Put the remaining mass on one. Divide the first (k+1)B turns into equal blocks. The first block should reach a, and each later block should multiply the current target by D.

Within any block, the probability of any turn having two special draws is at most B(kq)² = 1/8. Otherwise there is always an affordable unit offer. To reach the next target, it suffices to see the current target’s ticket in the first draw r times. Use r = a in the first block and r = D thereafter. Its probability p satisfies Bp ≥ 8r. If H counts hits, the probability of fewer than r is at most

```text
2^r E[2^(−H)] = 2^r (1−p/2)^B ≤ exp(−3r) ≤ 1/4.
```

Thus every successful prefix has conditional probability at least 1/2 of clearing the next block. After all blocks, the capital is at least aD^k and every offer is affordable. Multiplying this score by 2^(−k−1) gives the lower bound. In Lean, the proof tracks the penalty 2^r−1 for the remaining number r of hits. It vanishes at the target and at least halves with each hit.

## Any optimal distribution needs many values

Take 512m³ ≤ n ≤ 512(m+1)³, with m ≥ 1,048,576. The unrestricted construction achieves at least (3/2)^m. Every law with k+1 tickets reaching this benchmark must satisfy m < 512k. Consequently the support of any optimizer grows at least on the order of n^(1/3). A dyadic law with O(n^(1/3)) values already achieves the unrestricted order of logarithmic growth.

Indeed, suppose 512k ≤ m. In the general upper bound take ε = 1/(256m) and b = 2^16. The four terms in the logarithm of the bound are controlled as follows.

```text
log(12/ε²) ≤ m/8,   k log b ≤ m/32,   n ε² ≤ m/16,   (k+4/ε)/b ≤ m/32.
```

For the first estimate, exp(m/16) ≥ (m/32)² ≥ 1024m. The sum is at most m/4, whereas exp(1/4) < 3/2. This contradicts the benchmark. The numerical threshold makes the elementary estimates immediate and is unlikely to be sharp.

## Sources and scope

[NumberMasterSupport.lean](NumberMasterSupport.lean) proves both bounds for the same score used in [NumberMasterGrowth.lean](NumberMasterGrowth.lean). The [MathOverflow discussion](https://mathoverflow.net/questions/449250/the-best-probability-distribution-for-the-game-of-number-master) and the [merged optimization proof](https://github.com/lefttosolve2/open-math-agents/pull/206837) address the original game. The latter reduces optimization to a finite problem for each horizon. The present result quantifies the cost of restricting support and leaves exact optimal distributions undetermined. Searches for prior results on Number Master and inspection of the five matching project PRs found no earlier support-size bound of this form. Priority has not been independently established.
