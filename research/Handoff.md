# Resume the proof project

Use the fork’s `codex/hundred-theorems` branch. The target is 100 substantive results, with a preference for open problems in probability and game theory. The checkpoint has 34 Lean-verified results. Ten answer public questions for which the search found no earlier proof or disproof. Zero have independently confirmed priority. The ledger gives each statement and the literature checked. [Research ledger](PriorityNotes.md)

## Start on a fresh checkout

From the repository root, sign in to GitHub CLI as the fork owner, then run `bash tools/oma.sh setup`. It installs the project checkout under `.oma/formal-conjectures` at the revision in `data/catalog.json`. The Lean version at this checkpoint is 4.33.1. To check the inspection counterexample, run the following from the repository root.

```sh
(cd .oma/formal-conjectures && lake env lean ../../research/games/InspectionGame.lean)
```

Run `bash research/games/check-penney.sh` to rebuild the Penney research modules, in import order, using that toolchain. Generated Lean libraries stay inside the ignored `.oma/` directory. The script can run independently of caches from the old Mac.

## Where the work stopped

- **Penney’s ante, Problem 27.** The six-bit marker family has size asymptotic to a positive constant times 4ⁿ/√n. Lean verifies the limit, the memberwise symmetry and the equal-weight upper bound. The paper prints coefficient one, although all equal-weight ordered pairs together have coefficient 1/√π. The ledger counts the density once and the earlier bijection and fairness once. [Verified theorem](games/PenneyFamilyDensity.lean) · [Leading constant and literature](games/PenneyProblem27.md)
- **Number Master, first question.** The expected score is at most N+1, with equality only at the point mass at one for N ≥ 1. The theorem uses the actual iid product measure on nonnegative real draws. Run `(cd .oma/formal-conjectures && lake env lean ../../research/games/NumberMaster.lean)`. For paired offers, the optimum over two-value laws has order N√N. The unrestricted optimum remains open. Run the same Lean command with [NumberMasterPairs.lean](games/NumberMasterPairs.lean) for the exact two-value formula, uniform bound and witness. The live catalog is still reviewing a statement for both versions. [Lean proof](games/NumberMaster.lean) · [Original question](https://mathoverflow.net/questions/449250/the-best-probability-distribution-for-the-game-of-number-master) · [Pending statement](https://github.com/lefttosolve2/open-math-agents/pull/156523)
- **Heterogeneous coin races.** The sharp bounds at fixed gaps follow from an exact characterization of the odd payoffs that decrease with symmetric noise. Check [HeterogeneousCoinRace.lean](games/HeterogeneousCoinRace.lean) using the same command as for Number Master. The original homogeneous problem is already solved.
- **Two baskets.** Run `bash research/games/check-baskets.sh` for the value of choosing the richer basket after play and for the prediction limits on all sufficiently successful strategies. [Results and prior work](games/TwoBaskets.md). The earlier official disproof already contains related estimates for optimal play.
- **Official submissions.** Kurkov’s complete proof merged under GlobalARB. The Speyer and inspection statements also merged under GlobalARB. The official repository subsequently merged a proof for Speyer and another submission for the inspection game. Check the latest state of these or any other catalog entries before opening a PR. The fork keeps the independent research proofs. [Kurkov proof](https://github.com/lefttosolve2/open-math-agents/pull/56457) · [Speyer statement](https://github.com/lefttosolve2/open-math-agents/pull/55781) · [Speyer proof PR](https://github.com/lefttosolve2/open-math-agents/pull/64642) · [Inspection statement](https://github.com/lefttosolve2/open-math-agents/pull/58510) · [Later merged inspection PR](https://github.com/lefttosolve2/open-math-agents/pull/59044)

The [saved submission files](submission-drafts/) use the original official Lean namespaces. They preserve the exact proof payloads prepared on the previous machine. The live catalog lists the marked-cycle problem as solved by RoaringRagnar. A different statement merged before the proof. The original statement proposal from GlobalARB is still open. The catalog likewise lists both Speyer and inspection as solved. [Merged marked-cycle statement](https://github.com/lefttosolve2/open-math-agents/pull/56004) · [Merged marked-cycle proof](https://github.com/lefttosolve2/open-math-agents/pull/63174) · [Original proposal](https://github.com/lefttosolve2/open-math-agents/pull/45010)


For each additional result, run the Lean checker, search for prior proofs, update the ledger, and report both the checked count and the independently confirmed novelty count. Submit eligible proofs to the official repository. [Official contribution instructions](https://lefttosolve.com/join.txt)
