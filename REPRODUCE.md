# Reproducing the preprint

Run commands from the repository root unless specified. [reproduce.py](reproduce.py) checks [SHA256SUMS](SHA256SUMS), copies the listed sources to a new temporary directory, excludes the prebuilt PDF, runs the requested checks and compares the inputs again. It never installs dependencies or uploads results. The manifest detects changed listed bytes. It is not a signature and does not check unlisted local files. Use a clean checkout or a freshly extracted archive.

## Standard library

```sh
python3 -B reproduce.py --integrity
python3 -B reproduce.py
```

Use Python 3.10 or newer. No network or packages are needed for these commands. The default exercises the seven policies, forward and backward graph checks, comparator enumeration, adverse examples, arithmetic, adversary, printed tables and regenerated Lean input declarations. Look for `Requested checks PASS`. The final standard run was also checked with two Python releases. [Run the policies](docs/CERTIFICATES.md) for an interactive example.

## Optional dependencies

The reference environment used Python 3.14.3 for the solver suite, Python 3.12.16 for PDF inspection, Lean 4.33.1 and pdfTeX 1.40.29 from TeX Live 2026. Pinned versions are in [requirements.txt](requirements.txt), [paper/requirements.txt](paper/requirements.txt), [lean-toolchain](lean/lean-toolchain) and [lake-manifest.json](lean/lake-manifest.json). The Python package lists are version pins, without vendored binaries. Use an interpreter supported by the packages on your platform. Provisioning may require network access. For example, in a fresh virtual environment on a POSIX system one can run

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt -r paper/requirements.txt
(cd lean && lake exe cache get && lake build Admission)
```

The last command assumes Lake and the pinned Lean toolchain are available. The checked-in lock file already selects Mathlib and its dependencies. For offline use, supply matching compiled libraries on `LEAN_PATH` and put the pinned `lean` and `leanchecker` on `PATH`. [Lean instructions](lean/README.md) give the standalone audit command. The reference run rebuilt this project's modules using preinstalled upstream dependencies.

## Select additional checks

```sh
python3 -B reproduce.py --solvers
python3 -B reproduce.py --paper
(cd lean && lake env python3 -B ../reproduce.py --lean)
(cd lean && lake env python3 -B ../reproduce.py --all)
```

Each command includes the default checks. With existing `LEAN_PATH` and separate interpreters, the full offline command from the root is

```sh
python3 -B reproduce.py --all --solver-python "$SOLVER_PYTHON" --pdf-python "$PDF_PYTHON" --identical-pdf
```

Here the two variables are absolute paths to Python executables with the corresponding requirements installed. Omit the two interpreter options when one environment contains all packages. Keep enough temporary space and allow several minutes, especially for the fresh kernel replay.

* **Solvers.** A second temporary directory starts with only the programs. It reconstructs the seven JSON files and checks every byte. Other tests rederive the endpoint equations, reconstruct seven vertices, exercise small global enumerations, check a singular basis and equal isolated roots, and recompute 33 forward and eight inverse values. The suite also requires a budget-limited run to report `UNKNOWN` with exit code 2. Different solver builds may choose different valid witnesses. See the [regeneration conventions](docs/CERTIFICATES.md).
* **Paper.** Install pdfLaTeX with Latin Modern, AMS mathematics and fonts, geometry, booktabs, xcolor and hyperref. The build uses three passes with shell escape disabled. Inspection checks authorship metadata, links, embedded fonts and rendered page bounds. The script prints whether the result is byte identical. `--identical-pdf` makes this mandatory. A different TeX distribution can change the bytes. For a local PDF and page renders run `python3 -B paper/build.py` followed by `python3 -B paper/preflight.py --png` with the appropriate interpreter. These two direct commands write to `output/pdf` and `tmp/pdfs` in the working copy.
* **Lean.** The strict build compiles 58 modules without using old project objects, checks all module declarations and executes normal and fresh kernel replays. It uses two threads by default. The audit prints theorem signatures and a digest of the complete diagnostic output. Run [verify_lean.py](code/verify_lean.py) directly with `--audit` to retain the diagnostic text.

## Individual solver commands

```sh
python3 -B code/search.py 5 5
python3 -B code/factor.py 4 6
python3 -B code/compact.py
python3 -B code/derive.py
python3 -B code/regenerate.py
python3 -B code/replay_bases.py
```

The first two are practical searches. One maximizes the span at fixed factor, the other minimizes the factor at fixed span. The third uses a sufficient 22-state template. [basis.py](code/basis.py) implements the paper's finite linear-system enumeration for tiny cases. Its worst-case search is exceptionally large. An interrupted search, failed interpolation or unclosed tree supplies no proof of infeasibility. The paper and Lean proofs of the sharp examples have no solver dependency.
