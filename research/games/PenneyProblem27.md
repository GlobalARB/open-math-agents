# Fair races outside R and E in Penney’s ante

Drexel, Peng and Richey ask for a large family outside both of their symmetry classes, with an explicit bijection. The construction attains a positive multiple of 4ⁿ/√n. Use the two six-bit markers P = 001011 and Q = 001101. Let v begin and end with P, and w begin and end with Q. Require equal numbers of ones. Of the four directed suffix-to-prefix comparisons, allow just the length-six matches from v to itself and w to itself, besides the full matches of each word with itself. The conclusions below hold for n sufficiently large. [Problem 27 and Definition 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p57/pdf#page=21)

## Why these pairs have constant winning probability

Write Hᵥ(t,s) for the number of binary strings of length t with s ones whose first hit of either target occurs at the end and equals v. Write A(t,s) for the number of avoiding strings. Treat counts at invalid indices as zero. Put h = 6, r = number of ones of v, and e = 3, the common marker weight. Appending v to a length-(t−n) avoiding prefix gives the identity for t≥n

```text
A(t−n,s−r) = Hᵥ(t,s) + Hᵥ(t−n+h,s−r+e).
```

Indeed a first hit occurring before the final v must overlap it. The only allowed overlap gives label v, ending exactly n−h places before the end. Cutting off the final n−h letters therefore gives the second class on the right. Conversely, append the last n−h letters of v to a first-v string in that class. Its trailing h letters are the marker, so the resulting string ends in v and its length-(t−n) prefix avoids both targets. The corresponding two classes for w satisfy the identical identity. Induction on t gives Hᵥ(t,s)=H𝓌(t,s) for every t,s. An explicit bijection lists the first-v strings at each (t,s) in lexicographic order and takes the first-w string of the same rank. It preserves the probabilities for every Bernoulli parameter. A target appears almost surely by independent disjoint trials, so each wins with probability one half.

Let x be the first n−h symbols of v and take n≥2h. The string xv already starts with v. In xw, an earlier target would have to be w overlapping the final w in h symbols. This would force x to be the first n−h symbols of w, impossible because x starts with P and w starts with Q. Thus swapping the last word changes whether the preceding context is admissible, excluding R. Definition 21 of E requires v=ab and w=ba. Nonempty a and b would give a cross-overlap, and an empty factor would give v=w, so E is excluded.

## How many pairs the construction supplies

Independently sample two fair n-bit words, and let Bₙ be the event that their numbers of ones are equal. Complement the second word and concatenate. Conditional on Bₙ, the 2n coordinates are uniformly balanced. Write cₙ = binom(2n,n)/4ⁿ for Pr(Bₙ). For any pattern on a fixed set of coordinates containing a ones and b zeros, its probability conditional on Bₙ is (n)ₐ(n)ᵦ/(2n)ₐ₊ᵦ, where (n)ⱼ is the falling factorial. This tends to 2⁻⁽ᵃ⁺ᵇ⁾. In particular the four end segments of bounded length converge jointly to four independent fair streams. Reverse the two streams grown inward from the right endpoints when comparing them with prefixes.

Prescribe the two ends of v to be P and the two ends of w to be Q, an event F. Its limiting probability conditional on Bₙ is 2⁻²⁴. Neither marker has a proper nonempty suffix starting with 00, and both start with 00 and end in 1. Hence every match of length less than six is excluded. At length six the only matches are the two prescribed ones. For 6<k<12 any match would force a nonempty proper suffix of one marker to be a prefix of a marker, also impossible. Under the limiting fair endpoint law conditional on F, any specified match of length k≥12 has probability 2⁻ᵏ. Each of its k comparisons involves a fresh random bit and no coordinate recurs. Consequently the conditional probability γ of no undesired match satisfies

```text
1 − 4 Σ_{k≥12} 2⁻ᵏ ≤ γ ≤ 1.
```

To pass from finite cutoffs to the infinite event, first consider k≤n/4. Revealing all four k-bit endpoints leaves two independent interiors of length m=n−2k under the unconditioned law. Given those endpoints, equality of the total weights has probability at most cₘ, the maximal atom of the difference of the two interior weights. Since (j+1)cⱼ₊₁=(j+1/2)cⱼ, m·cₘ≤n·cₙ and cₘ/cₙ≤2 for this range. A specified match therefore has conditional probability at most 2·2⁻ᵏ given Bₙ. For k>n/4 its unconditioned probability is still 2⁻ᵏ, even for a self-match. In that case the first n−k symbols determine the whole word by periodicity. Cross-matches prescribe k independent bits in the other word. The conditional probability of any such match with k<n is at most 4n·2⁻ⁿᐟ⁴/cₙ, which tends to zero. These bounds show that after first taking n to infinity the probability missed by truncating at K tends to zero with K.

Stirling’s formula gives cₙ ∼ 1/√(πn). Thus the size of the family is asymptotic to

```text
(2⁻²⁴ γ / √π) · 4ⁿ/√n .
```

The original authors derive biased winning probabilities using weighted correlations and give earlier explicit bijections. Guibas and Odlyzko’s correlation method is prior art for matching these correlations. Here the contribution under study is the positive-density family outside R and E with a bijection at every length and weight. The fixed-cutoff limits, uniform tail bound and positive lower bound are assembled in `family_density`. The theorem `member_symmetry` links the same family to the explicit bijection, fairness, and the two exclusions. [Lean proof](PenneyFamilyDensity.lean) · [Original paper](https://doi.org/10.37236/13609) · [Guibas and Odlyzko](https://doi.org/10.1016/0097-3165(81)90005-4)

## The coefficient in the published question

Problem 27 on page 22 writes ∼ 4ⁿ/√n, with no constant or alternative definition of ∼. Under the usual ratio-one convention the specified coefficient is impossible. The paper requires equal weight. Complementing the second word counts all such ordered pairs by the central binomial coefficient, asymptotic to 4ⁿ/√(πn). The theorem `balanced_coefficient_bound` gives the resulting upper bound 1/√π < 1 for every equal-weight family with a limiting coefficient. The marker construction attains the order of growth suggested by the authors’ explanation. The search on 30 November 2026 located earlier positive-density constructions for property R and a proof of Conjecture 14 within R. Neither covers these marked pairs outside R and E. [Published question](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p57/pdf#page=22) · [Bóna, Maga and Richey](https://arxiv.org/html/2606.06655v2) · [Conjecture 14](https://github.com/discord9/penney-property-r-density)
