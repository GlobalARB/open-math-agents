# Resume the proof project

Use the fork’s `codex/hundred-theorems` branch. The target is 100 substantive results, with a preference for open problems in probability and game theory. The checkpoint has 41 Lean-verified results. Twelve answer public questions or empirical formula families for which the search found no earlier proof or disproof. Zero have independently confirmed priority. The ledger gives each statement and the literature checked. [Research ledger](PriorityNotes.md)

## Start on a fresh checkout

From the repository root, sign in to GitHub CLI as the fork owner, then run `bash tools/oma.sh setup`. It installs the project checkout under `.oma/formal-conjectures` at the revision in `data/catalog.json`. The Lean version at this checkpoint is 4.33.1. To check the inspection counterexample, run the following from the repository root.

```sh
(cd .oma/formal-conjectures && lake env lean ../../research/games/InspectionGame.lean)
```

Run `bash research/games/check-penney.sh` to rebuild the Penney research modules, in import order, using that toolchain. Generated Lean libraries stay inside the ignored `.oma/` directory. The script can run independently of caches from the old Mac.

The permutation game has separate checks. Run these from the repository root.

```sh
bash research/games/check-window.sh
(cd .oma/formal-conjectures && lake env lean -j2 ../../research/games/permutation-penney/ThreePatternPenney.lean)
python3 research/games/permutation-penney/verify.py
```

For Question 7.1, use `WindowRace.Law.wins_at_every_length` with memory k−1, one-label probability 1/k!, and start time t=n−k. Prove the hypotheses for ranks of overlapping iid continuous observations. The next target is the lag-one advantage and the bound on later overlaps for k≥8. The r in the Lean comparison is a survival lower bound below one. The r in the prose proof is a reciprocal above one. The finite Python checks for k=4 through 7 still need Lean certificates.

## Where the work stopped

- **Penney’s ante, Problem 27.** The six-bit marker family has size asymptotic to a positive constant times 4ⁿ/√n. Lean verifies the limit, the memberwise symmetry and the equal-weight upper bound. The paper prints coefficient one, although all equal-weight ordered pairs together have coefficient 1/√π. The ledger counts the density once and the earlier bijection and fairness once. [Verified theorem](games/PenneyFamilyDensity.lean) · [Leading constant and literature](games/PenneyProblem27.md)
- **Next Penney work.** After the 17 modules pass, see [the separate permutation game](games/permutation-penney/Proof.md). Lean already covers triples at all stopping lengths in [ThreePatternPenney.lean](games/permutation-penney/ThreePatternPenney.lean). Run `python3 research/games/permutation-penney/verify.py` for the finite checks. The general rotation theorem and sharp margin are written in prose. An [earlier solution of Question 7.2](https://isitsolved.com/journal/2611.00128/the-minimum-rotation-advantage-in-permutation-penney-games) establishes the same sharp margin. Audit the original Questions 7.1 and 7.2 and look for prior work. The first-hit estimates are now in [WindowRace.lean](games/WindowRace.lean). The remaining work for Question 7.1 includes connecting permutation overlaps to those estimates, proving the tail bound and treating the small cases. Count only a completed substantive result.
- **Number Master.** The single-draw optimum is N+1, uniquely at the point mass at one when N≥1. The paired optimum over two-value laws has order N√N. For all laws the logarithm of the paired optimum has order N^(1/3). The bounds do not specify the exact maximizing law. Run `(cd .oma/formal-conjectures && lake env lean ../../research/games/NumberMasterGrowth.lean)` and substitute [NumberMaster.lean](games/NumberMaster.lean) or [NumberMasterPairs.lean](games/NumberMasterPairs.lean) for the earlier results. [Paired growth theorem](games/NumberMasterGrowth.lean) · [Original question](https://mathoverflow.net/questions/449250/the-best-probability-distribution-for-the-game-of-number-master) · [Merged finite search proof](https://github.com/lefttosolve2/open-math-agents/pull/206837)
- **Heterogeneous coin races.** The sharp bounds at fixed gaps follow from an exact characterization of the odd payoffs that decrease with symmetric noise. Check [HeterogeneousCoinRace.lean](games/HeterogeneousCoinRace.lean) using the same command as for Number Master. The original homogeneous problem is already solved.
- **Two baskets.** Run `bash research/games/check-baskets.sh` for the value of choosing the richer basket after play and for the prediction limits on all sufficiently successful strategies. [Results and prior work](games/TwoBaskets.md). The earlier official disproof already contains related estimates for optimal play.
- **Matching pennies.** The first correction to the value of the candidate triangle-plus-pairs strategy is strictly negative in the normalized expansion. The unrestricted game remains open. [Proof](games/MatchingRate.lean)
- **Number Master with limited support.** For a fixed s≥2 values the best paired score grows as N^((s+1)/2). Optimizing over all laws requires at least order N^(1/3) values. Run `bash research/games/check-support.sh`. [Proof and constants](games/NumberMasterSupport.md)
- **Betting on a beta-biased coin.** Run `bash research/games/check-beta.sh`. We characterize all optimal first stakes, prove the slope 1/2 in Sawin’s large-prior question and classify the separate regime where both prior parameters grow proportionally to the horizon. [Strategy](games/BetaPolicy.lean) · [Slope](games/BetaLimit.lean) · [Proportional priors](games/BetaRegime.lean)
- **Word races at exact stopping lengths.** Run `bash research/games/check-window.sh` for the finite-dependence comparison and its application to iid uniform words on at least four symbols. [Explanation](games/WindowWords.md). The general permutation question is separate.
- **Beta-coin refinements.** The uniform small-b cutoff is 2^(1−N) b N^b exp(O(b)). The proposed large-b remainder O(1/(bN)) fails. We count the small-b theorem once and keep the rate correction with the earlier large-prior result. [Derivation](games/BetaGame.md) · [Small b](games/BetaSmall.lean) · [Large-b rate](games/BetaRate.lean)
- **Official submissions.** Kurkov’s complete proof merged under GlobalARB. The Speyer and inspection statements also merged under GlobalARB. The official repository subsequently merged a proof for Speyer and another submission for the inspection game. Check the latest state of these or any other catalog entries before opening a PR. The fork keeps the independent research proofs. [Kurkov proof](https://github.com/lefttosolve2/open-math-agents/pull/56457) · [Speyer statement](https://github.com/lefttosolve2/open-math-agents/pull/55781) · [Speyer proof PR](https://github.com/lefttosolve2/open-math-agents/pull/64642) · [Inspection statement](https://github.com/lefttosolve2/open-math-agents/pull/58510) · [Later merged inspection PR](https://github.com/lefttosolve2/open-math-agents/pull/59044)

The [saved submission files](submission-drafts/) use the original official Lean namespaces. They preserve the exact proof payloads prepared on the previous machine. The live catalog lists the marked-cycle problem as solved by RoaringRagnar. A different statement merged before the proof. The original statement proposal from GlobalARB is still open. The catalog likewise lists both Speyer and inspection as solved. [Merged marked-cycle statement](https://github.com/lefttosolve2/open-math-agents/pull/56004) · [Merged marked-cycle proof](https://github.com/lefttosolve2/open-math-agents/pull/63174) · [Original proposal](https://github.com/lefttosolve2/open-math-agents/pull/45010)


For each additional result, run the Lean checker, search for prior proofs, update the ledger, and report three counts in every update – verified results out of 100, public questions or formula families with no earlier resolution found, and independently confirmed new results. Submit eligible proofs to the official repository. [Official contribution instructions](https://lefttosolve.com/join.txt)
