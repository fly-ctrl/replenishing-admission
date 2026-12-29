# Verification scope

This is a guide to what each check establishes. The mathematical proofs can be read in the [paper](../output/pdf/admission.pdf). The [Lean map](../lean/README.md) and [reproduction instructions](../REPRODUCE.md) provide entry points.

## Claim by claim

| Statement | Evidence | Boundary |
|---|---|---|
| One policy for every finite public word and every comparator plan | [Protocol](../lean/Admission/Protocol.lean) equates a separate chronological definition with the annotated streams used in [Model](../lean/Admission/Model.lean). | A price is a mathematical real. Deterministic policies see no comparator bits. |
| Exact bounded realization | [Equivalence](../lean/Admission/Equivalence.lean), [Budget](../lean/Admission/Budget.lean) and the constructions they import | A new policy witnesses the same guarantee. There is no promise to copy the actions of a given policy. |
| Bounded supply tests and rational adversaries | [Budgets](../lean/Admission/Budgets.lean), [Obstruction](../lean/Admission/Obstruction.lean) | The two supply counts are total units and runs of consecutive fills. A supremum over finite budgets need not be witnessed by one such budget on the strength of this argument. |
| Attainment, rational pieces, algebraic degree and threshold dimension | [Optimal](../lean/Admission/Optimal.lean), [Frontier](../lean/Admission/Frontier.lean), [Piecewise](../lean/Admission/Piecewise.lean), [PriceRank](../lean/Admission/PriceRank.lean), [Dimension](../lean/Admission/Dimension.lean) | The degree equality requires a rational span and optimizes across finite optimal certificates. No assertion about the number of constants in arbitrary real programs follows. |
| Two exact points | [Four units](../lean/Admission/QuinticExact.lean), [irreducibility](../lean/Admission/QuinticDegree.lean), [five units](../lean/Admission/FiveExact.lean), [memory](../lean/Admission/FiveBits.lean) | The 17-state lower bound covers all lawful finite devices. The 22-state example uses thresholds. |
| Exact synthesis and its bit-operation upper bound | Paper §5.2, with [basis program](../code/basis.py) and [regression tests](../code/replay_bases.py) | The proof is mathematical. The program and its runtime are outside the Lean claims. The double exponential is in the numerical capacity. |

## What the computation checks

1. [certificate.py](../code/certificate.py) tests every stock, price, local allowance and common transition. [algebra.py](../code/algebra.py) distinguishes zero at an isolated root using polynomial gcds and Sturm counts. The inputs describe exact values.
2. [validate.py](../code/validate.py) deletes the rows, constructs the product with actual comparator stock and relaxes worst-case loss forward. [reverse.py](../code/reverse.py) independently constructs reachable pairs and computes worst suffix losses backwards. It uses only standard-library modules and a separate arithmetic implementation.
3. A stop is legal at every vertex. Open refusal intervals use their supremum. A positive-weight path from the initial pair still has positive loss for sufficiently close legal offers. A reachable positive cycle can be repeated enough times to pay for its approach. With no positive cycle, deleting cycles leaves a path of at most $|V|-1$ edges with at least as much loss. These graph checks cover every legal price and every finite prefix of the **supplied** policies.
4. [proof_tables.py](../code/proof_tables.py) checks the exact displayed data and 378 and 735 inequalities. [proof_arithmetic.py](../code/proof_arithmetic.py) checks scalar steps. [derive.py](../code/derive.py) independently recovers the endpoint equations before comparing their values with the tables. The two emitted Lean table sources must match the files used by the kernel byte for byte.
5. The standard suite also compares a literal comparator and a stock dynamic program on 27,342 short and 14,700 longer prefixes, rejects 34 adverse cases, and checks a six-leaf adversary. [check_player.py](../code/check_player.py) separately checks all 71 state labels and ties, exact perturbations, the paper examples, streaming input and a delayed positive cycle. These tests are finite.
6. [experiments.py](../code/experiments.py) recomputes 33 forward and eight inverse examples. [regenerate.py](../code/regenerate.py) recovers seven distributed witnesses, with explicit templates and proof-coordinate conventions described in the [guide](CERTIFICATES.md). A solver result can aid discovery. The all-policy lower bounds for the two main examples have mathematical and Lean proofs.

## Trust boundary

All 58 project modules are rebuilt with warnings treated as errors. The separate diagnostic covers 1,649 module entries and 1,644 different names. The only transitive axioms found are `propext`, `Classical.choice` and `Quot.sound`. The verifier checks all project modules with `leanchecker` and offers a fresh replay of their import closure. No SMT proof, solver process or native code decision is trusted as a Lean proof. Replay still uses the same Lean distribution and kernel.

Formal checking does not judge historical priority, interpretations of the physical world or the accuracy of every sentence in the paper. It does not certify the Python code, solver implementations, wall-clock complexity, a network service or a hardware representation of real numbers. See [AI contribution](AI.md).
