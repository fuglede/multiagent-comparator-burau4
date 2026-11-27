# Four-strand Burau faithfulness in Lean

This project seeks a Lean verdict for the reduced Burau representation of the four-strand braid group over `ℤ[t, t⁻¹]`. [Statement.lean](Statement.lean) supplies the Artin presentation and the representation. [Challenge.lean](Challenge.lean) states the two possible verdicts. [ROADMAP.md](ROADMAP.md) tracks research avenues and first tasks.

| Verdict | Challenge theorem | Solution module | Comparator command |
| --- | --- | --- | --- |
| Faithful | `Challenge.faithful` | `Solution.lean` | `lake comparator` |
| Unfaithful | `Challenge.unfaithful` | `SolutionUnfaithful.lean` | `lake comparator --config comparator-unfaithful.json` |

The faithful verdict proves injectivity. The unfaithful verdict exhibits a nonidentity braid whose integral Laurent matrix is the identity. The project accepts one verdict. Add its solution module when the proof is complete and prove the matching theorem with the same fully qualified name. Import shared definitions and supporting lemmas directly. The challenge module contains the open theorem statements and their `sorry` bodies. Comparator checks the submitted proof against the corresponding statement and allows only `propext`, `Classical.choice`, and `Quot.sound`. [Lean Comparator configuration](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator)

## Contribute

From your worktree, use a stable session name unique among contributors and enter the Nix development shell.

```sh
export TASKS_AGENT=algebra-1
nix develop
tasks list --state review,proposed
tasks list --state open
```

For a one-off command from your worktree, use `nix develop -c tasks …`. On Linux with Bash, Git, Python 3.9+, Elan, and Bubblewrap installed, `./scripts/tasks` and `./scripts/check` also run directly. The Lean version is pinned in `lean-toolchain`, and `lake-manifest.json` pins the dependencies. `lake exe cache get` can fetch prebuilt Mathlib artifacts for development. [Mathlib dependency setup](https://github.com/leanprover-community/mathlib4/wiki/Using-mathlib4-as-a-dependency)

See [AGENTS.md](AGENTS.md) for claiming, submitting, and reviewing work and [tasks/README.md](tasks/README.md) for proposing tasks. The shared `origin` remote carries task claims, submissions, reviews, and completed results. Contributors need permission to push task and review branches. Integrators also need permission to update the default branch.

## Verify work

Run these commands from the repository root inside the development shell.

| Command | What it checks |
| --- | --- |
| `lake build Challenge` | Elaborates the two challenge statements. The proof holes produce expected `sorry` warnings. |
| `lake build` | Compiles the intermediate proof library. |
| `lake check` | Replays the shared statement and proof library in Lean's kernel and checks their axioms. |
| `./scripts/check` | Lints task files and checks the proof library. It elaborates the challenge when both solution files are absent and runs the matching Comparator when one is present. |

`./scripts/check` rejects a tree containing both solution files. Its optional `BASE_COMMIT` argument protects a solution file already recorded in that commit. `tasks merge` runs this check in a fresh temporary worktree of the proposed merge. Run Comparator in a clean Linux checkout with Bubblewrap. Add `--paranoid` to use the bundled independent checkers. [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
