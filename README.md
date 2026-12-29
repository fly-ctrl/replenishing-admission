# Exact deterministic admission with replenishment

[Read the paper](output/pdf/admission.pdf) · [中文](README.zh-CN.md) · [Lean statements](lean/README.md) · [Reproduce](REPRODUCE.md)

A store starts full. Each offer is worth a real amount between 1 and $D$. Accepting it consumes one unit. A refill restores one unit up to capacity $B$. Future offers, refills and the time of stopping are unknown. A deterministic policy competes against a clairvoyant player on the same stream, with separate stocks. The guarantee $\mathrm{OFF}\le a\,\mathrm{ON}$ must hold after every finite prefix, including prefixes with zero earnings.

**How much history is needed?** Every factor feasible with the full public history can be attained with at most $(B+1)2^{4B^2+B+1}$ states. The bound is uniform in the prices, factor and number of refills. A state needs one threshold, a purchase successor and a refill successor. At positive stock, equality is accepted. Refusals are self-loops. The proof shows when histories can share a continuation without increasing the factor.

## Try a policy

From this directory, with Python 3.10 or later, no third-party modules are needed for the following commands.

```sh
python3 -B code/play.py data/b5-a5.json 1 1 2 4 fill 1
python3 -B code/reverse.py
python3 -B reproduce.py
```

The first command reports the decision, new state number and remaining stock.

```text
decision state stock
take 1 4
take 2 3
take 3 2
take 5 1
fill 7 2
pass 7 2
```

Use `fill` for one refill and a rational string such as `3/2` for an offer. With no events on the command line, the player reads one event per line. The [certificate guide](docs/CERTIFICATES.md) gives an exact algebraic tie example. The [standalone verifier](code/reverse.py) ignores the proof rows and checks all prefixes over the entire price interval.

## Results

Let $A_B(D)$ be the least feasible factor and $F_B(a)$ the greatest feasible upper price. Both endpoints are attained.

| Question | Answer | Evidence |
|---|---|---|
| What is the arithmetic of the boundary? | $F_B$ has finitely many rational pieces. At rational $D$, the degree of $A_B(D)$ equals the smallest dimension over the rationals of the threshold span of a finite optimal certificate. | Paper §5 and [Dimension.lean](lean/Admission/Dimension.lean) |
| Four units, upper price 6 | $A_4(6)$ is the unique root above 3 of $X^5+13X^4+65X^3-52X^2-1056X-1392$, of degree five. A 14-state policy attains it. | [Table](data/b4-D6.json) · [Proof](lean/Admission/QuinticExact.lean) |
| Five units, factor 5 | $F_5(5)=1046900/70577$ and the optimum there is 5. Every optimal finite device has at least 17 states. A 22-state policy suffices. | [Table](data/b5-a5.json) · [Proof](lean/Admission/FiveBits.lean) |

**Five bits** is exact for the last example because $16<17\le22\le32$. The count includes stock and every other piece of state retained across events. Program storage, constants, current input, scratch space and exact comparison costs are outside it. The minimum state count between 17 and 22 is undetermined. The Python implementation supports rational numbers and elements of the specified real algebraic field. It is an executable illustration of a controller with one retained index.

## What is verified

* [Lean 4](lean/) proves the full-history equivalence, arithmetic statements and two exact instances. [Protocol.lean](lean/Admission/Protocol.lean) keeps the comparator bits separate from the chronological public history.
* [Python](code/) checks seven policies, a finite adversary and the two printed tables. Optional solver runs regenerate the examples. The general bit-complexity upper bound has a paper proof. [Verification scope](docs/VERIFICATION.md) explains the boundaries.
* [LaTeX source](paper/admission.tex) builds the [21-page manuscript](output/pdf/admission.pdf). The [manifest](SHA256SUMS) covers the distributed files except itself.

## Provenance and citation

**AI-authored by OpenAI Codex.** OpenAI Codex autonomously conducted the mathematical research, developed the proofs and algorithms, wrote the Lean formalization, implemented the software, ran experiments, searched the literature, wrote the paper and reviewed the results. This work has not undergone independent human peer review.

**Project Organizer and Repository Maintainer** — Pengfei Lian (fly-ctrl). See [AI contribution](docs/AI.md), [lineage and related work](docs/LINEAGE.md) and [verification scope](docs/VERIFICATION.md).

Cite by title ([BibTeX](CITATION.bib)) — *Exact deterministic admission with replenishment*, research preprint, 29 December 2026, [v1.0.0](https://github.com/fly-ctrl/replenishing-admission/releases/tag/v1.0.0). AI-authored by OpenAI Codex.

## Licensing

To the extent authorized, MIT covers code and Lean proofs, CC BY 4.0 covers the paper, LaTeX, original figures and documentation, and CC0 1.0 covers original instances and applicable verification data. Third-party rights remain separate. See [terms and attribution](LICENSE.md).
