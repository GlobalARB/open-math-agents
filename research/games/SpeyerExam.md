# The best grade a multiple-choice exam can give

With four independent yes-or-no decisions, five offered answers, and an 80% chance of getting each bit right, the smallest grading error is **9.04%**. A grading error occurs when the student solves the problem correctly and submits a wrong answer, or solves it incorrectly and submits the right answer. David Speyer asked how an instructor should choose the answers on the page to minimize this disagreement. [Original question and author’s clarification](https://mathoverflow.net/questions/260286/game-theory-of-writing-multiple-choice-tests#comment642503_260286)

## Four bits and five choices

A four-bit solution has sixteen possible answers. Let the instructor start with a center and take its four neighbors, each obtained by changing one bit. The five answers nearest the center carry the greatest probability if each bit agrees with its center with probability $p$. Their combined mass is $S=p^4+4p^3(1-p)$.

At $p=4/5$, the center has mass $256/625$, and each neighbor has mass $64/625$. Together they have mass $512/625$. The optimal strategy recognizes every independently correct solution under a signal-preserving tie rule. It grades half of all submissions correct. The student independently solves the problem with probability $256/625$, leaving an error probability of $1/2-256/625=113/1250=9.04\%$.

The center need not be the true answer. The instructor who knows the truth chooses which of the five positions the truth occupies. The center receives probability $1/2$, and each of the four neighboring positions receives probability $1/8$. Treating the most conspicuous answer as certainly correct would give the student information the question did not intend.

## Any number of bits and choices

For $k$ independent bits and $a$ answer choices, let $S$ be the sum of the $a$ largest individual word probabilities under the biased coin law. A word with $j$ ones has probability $p^{k-j}(1-p)^j$. There are $\binom{k}{j}$ words on that level. Start at $j=0$ and take words until the list contains $a$ of them. For $p>1/2$, the optimal error is

$$
   \frac{p^k}{S}-p^k.
$$

This is the infimum for every way the student can resolve a posterior tie. The instructor attains it when the student chooses the independently computed answer whenever that answer has maximum posterior probability.

## Why every instructor faces this bound

Write $K(t,s)$ for the probability that a student independently reports word $s$ when the truth is $t$. For an offered list $C$, write $w(t)$ for the joint probability that $C$ appears and $t$ is the truth. After seeing $C$ and $s$, the student chooses a maximizer of $w(t)K(t,s)$. Call the maximum $f(s)$.

Changing one signal bit can change any likelihood by at most a factor $p/(1-p)$ when $p<1$. The same bound holds for the maximum. Consequently a list of size $a$ can carry at most a fraction $S$ of the total $f$-mass. To see this, split the cube according to the first bit. Each half receives between $1-p$ and $p$ of the total mass. Apply the same argument inside each half. Give the half with the larger conditional concentration the full allowed fraction $p$, and the other half $1-p$. Induction gives precisely the bound for the $a$ heaviest independent-coin outcomes. Skorski’s Theorem 10 proves a related majorization for bounded-bias binary sources. [Skorski, *Learning Finite-Memory Binary Sources*](https://arxiv.org/html/2610.40845v1)

For every $t$ on the list, $f(t)\ge p^k w(t)$. Thus the total $f$-mass for that list is at least $p^k/S$ times its probability of being offered. Summing over the possible lists shows that the student submits a correct answer with probability at least $p^k/S$. The raw answer is correct with probability $p^k$. The probability of disagreement is at least the difference.

## How the instructor attains the bound

Let $H$ be a set of $a$ heaviest words. After learning the truth $t$, the instructor samples an offset $h\in H$ with weight $K(0,h)+\delta$. The instructor chooses the center $z=t\mathbin{\mathrm{xor}}h$, then offers the set obtained by applying that same exclusive-or shift to every member of $H$. The set always contains the truth.

For each signal $s$ and possible truth $t$, multiplying the one-bit likelihoods shows that $K(z,t)K(t,s)\le p^k K(z,s)$. The best posterior answer therefore gives a correct-submission probability of at most $p^k(1+2^k\delta)/(S+a\delta)$. If several centers give the same displayed list, the maximum of their sum is at most the sum of their maxima, so the bound still holds.

When $\delta>0$ and the independently computed answer is on the list, it is the unique posterior maximizer. This follows from the preceding likelihood inequality and the strict inequality $K(t,s)<p^k$ for $t\ne s$. No independently correct solution is marked wrong. Sending $\delta$ to zero proves the stated infimum. With signal-preserving ties, the unperturbed choice $\delta=0$ attains it. At $p=1$ the student always knows the truth and the same formula gives zero.

The original discussion contains one numerical example for a different strategy. I found no published solution of the exact exam-design problem in the public sources checked. [Original discussion](https://mathoverflow.net/questions/260286/game-theory-of-writing-multiple-choice-tests)
