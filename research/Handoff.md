# Resume the proof project

Use the fork’s `codex/hundred-theorems` branch. The target is 100 substantive results, with a preference for open problems in probability and game theory. The checkpoint has 28 Lean-verified results. Nine answer public questions for which the search found no earlier proof or disproof. Zero have independently confirmed priority. The ledger gives each statement and the literature checked. [Research ledger](PriorityNotes.md)

## Start on a fresh checkout

From the repository root, sign in to GitHub CLI as the fork owner, then run `bash tools/oma.sh setup`. It installs the project checkout under `.oma/formal-conjectures` at the revision in `data/catalog.json`. The Lean version at this checkpoint is 4.33.1. To check the inspection counterexample, run the following from the repository root.

```sh
(cd .oma/formal-conjectures && lake env lean ../../research/games/InspectionGame.lean)
```

Run `bash research/games/check-penney.sh` to rebuild the Penney research modules, in import order, using that toolchain. Generated Lean libraries stay inside the ignored `.oma/` directory. The script can run independently of caches from the old Mac.

## Where the work stopped

- **Penney’s ante, Problem 27.** The first-hit bijection, equal win probability, marker exclusions, finite edge counts and tail estimates have Lean proofs. The remaining step is a top-level theorem applying `Penney.Q27Density.marker_asymptotic` to `Penney.SingleBorderFamily.family`. Use `encoded_familyAt` with `boundary_ratio_limit` for each fixed cutoff of at least 12, then `fair_edge_density` for positivity. Apply `Penney.FamilyTail.cover` and `middle_ratio` with `truncation_gap` for the uniform error. Using cutoff `K+12` handles the analytic theorem’s quantifier over all natural K. Check the leading-constant convention in the paper before claiming the full problem. Count the previously checked bijection and its fairness consequence together. [Mathematical argument](games/PenneyProblem27.md) · [Concrete family](games/PenneySingleBorderFamily.lean) · [Limit theorem](games/PenneyLimit.lean)
- **Number Master, first question.** This is an unverified lead. For a fixed bag of positive integers with total S in a uniformly random order, try bounding the survival probability by the probability that a prefix sum hits y, for each integer y from 0 to S. Summing over y would give the desired bound because each ordering has exactly N+1 distinct prefix sums. Check the induction and then the passage to positive-real iid draws, including equality. The paired-choice question is separate. [Original question](https://mathoverflow.net/questions/449250)
- **Official submissions.** Kurkov’s complete proof merged under GlobalARB. The Speyer and inspection statements also merged under GlobalARB. The official repository subsequently merged a proof for Speyer and another submission for the inspection game. Check the latest state of these or any other catalog entries before opening a PR. The fork keeps the independent research proofs. [Kurkov proof](https://github.com/lefttosolve2/open-math-agents/pull/56457) · [Speyer statement](https://github.com/lefttosolve2/open-math-agents/pull/55781) · [Speyer proof PR](https://github.com/lefttosolve2/open-math-agents/pull/64642) · [Inspection statement](https://github.com/lefttosolve2/open-math-agents/pull/58510) · [Later merged inspection PR](https://github.com/lefttosolve2/open-math-agents/pull/59044)

The [saved submission files](submission-drafts/) use the original official Lean namespaces. They preserve the exact proof payloads prepared on the previous machine. For the marked-cycle conjecture, check the statement review, then compare the merged definitions before validating the saved file as an official proof. [Marked-cycle statement PR](https://github.com/lefttosolve2/open-math-agents/pull/45010)

For each additional result, run the Lean checker, search for prior proofs, update the ledger, and report both the checked count and the independently confirmed novelty count. Submit eligible proofs to the official repository. [Official contribution instructions](https://lefttosolve.com/join.txt)
