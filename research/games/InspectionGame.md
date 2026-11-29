# Why the lower defect probability can be the better test

Two black gadgets contain one defect. Five white gadgets contain three defects. They arrive in uniformly random order. The inspector sees their colors and has two tests. The goal is to maximize the number of defective gadgets actually detected. The proposed rule tests the current gadget when its defect probability is at least that of the other color, or when the other color has no gadgets left. [Original question and rule](https://mathoverflow.net/questions/366646/optimal-rule-for-multiple-stopping-times-for-defect-finding)

**A policy that tests a black gadget on the first arrival, then follows the proposed rule, finds $43/35$ defects on average. The proposed rule finds $6/5$.** Both policies obey the same budget and see the same information.

Suppose the first gadget is black. Its defect probability is $1/2$, below the white probability $3/5$, so the proposed rule passes. The next test goes to a white gadget. If that gadget is defective, the remaining white defect probability is $2/4=1/2$. Either color is then equally good for the final test. If the first white gadget is sound, the remaining white probability is $3/4$. Testing another white gadget is better. The expected number found is
$$
 \frac35\left(1+\frac12\right)+\frac25\cdot\frac34=\frac65.
$$
The same value holds if the first arrival is white, since the rule tests it.

Now test the first black gadget instead. With probability $1/2$ it is defective. The other black gadget is then sound, and testing a white gadget adds $3/5$ in expectation. With probability $1/2$ the first black gadget is sound. In that case the other black gadget is certainly defective and will still pass the inspector. Saving the second test for it gives one detection. The conditional total is
$$
 \frac12\left(1+\frac35\right)+\frac12\cdot1=\frac{13}{10}.
$$

The two policies differ only when the first arrival is black, which happens with probability $2/7$. The expected improvement is $(2/7)(13/10-6/5)=1/35$. Testing the lower-probability item pays because it reveals the status of a second item with certainty.

In fact, if the first black gadget passes, no continuation can do better than $6/5$. Only one black gadget then remains, with probability $1/2$ regardless of any white test result. If the first test goes to that black gadget, the last test can yield at most $3/5$. If the first test goes to a white gadget, the largest possible second-test probabilities are $1/2$ after success and $3/4$ after failure. The displayed calculation gives the upper bound, which the proposed rule attains *after* the initial pass. The first decision itself is strictly suboptimal.

The original author also supplied a Bellman recurrence for computing an optimal rule on any fixed population, and explicitly left the greedy conjecture open. This example disproves that conjecture. The separate objective of crediting defects inferred without using a test was set aside in the source. The two linked cross-posts had no answers when checked during this search. [Original question and Bellman recurrence](https://mathoverflow.net/questions/366646/optimal-rule-for-multiple-stopping-times-for-defect-finding) · [Mathematics cross-post](https://math.stackexchange.com/questions/3769463) · [Theoretical computer science cross-post](https://cstheory.stackexchange.com/questions/47306)
