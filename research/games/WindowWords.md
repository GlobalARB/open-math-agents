# Penney races at each exact stopping length

Two distinct words A and B of the same length L ≥ 2 compete on a single sequence of independent uniform draws from q ≥ 4 symbols. For a word W, let c(W) count how many of A and B have their last L−1 letters equal to the first L−1 letters of W. Self-matches count.

**If c(A) < c(B), then at every length n > L the probability that the first hit ends at n and is A strictly exceeds the corresponding probability for B.** At length L the two probabilities coincide. For example, take A = 100 and B = 000. Both words can immediately precede B, and neither can immediately precede A. The conclusion holds over any alphabet containing 0 and 1 with at least four symbols.

## Why this test works

For d between 0 and L, let c_d(W) count the analogous matches of length L−d. For each match, two windows starting d places apart specify exactly L+d letters. Distinct predecessor words produce disjoint events. Thus the probability that either word appears now and W appears d steps later is exactly c_d(W) q^(−L−d). In particular, the lag-one probability gap is at least q^(−L−1), and each lag-d probability is at most 2 q^(−L−d).

The first-hit comparison in [WindowRace.lean](WindowRace.lean) shows that these geometric bounds make the lag-one gap dominate all later effects when q ≥ 4. The [word proof](WindowWords.lean) works directly with the infinite product of uniform measures on the alphabet. The avoidance event for windows wholly before a new window depends only on earlier coordinates. Independence of disjoint coordinate sets factors that event from any specified one- or two-window test. Overlapping windows themselves need no independence assumption.

The earlier [pattern waiting-time formulas](https://arxiv.org/abs/1302.4859) give generating functions and winning probabilities. The present criterion compares the individual coefficients at every length. It does not decide the case of equal immediate predecessor counts.
