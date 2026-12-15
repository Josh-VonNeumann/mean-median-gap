# Sharp stability and loss of uniformity for the mean–median gap

This companion contains the Lean proof project, numerical and symbolic checks, and reference outputs. All examples use explicitly specified distributions. No empirical data, manuscript files or TeX installation are needed.

## Quick check

Run from this directory with Python 3.12. The two checks below use only the standard library. They exercise the endpoint estimates in Supplement S2, including the case of a positive lower slope before the split.

```sh
python3 checks.py small tailcap
```

A successful run prints `Matched small.txt` and `Matched tailcap.txt`. On Windows use `py -3.12` or your Python interpreter in place of `python3`.

## All fourteen checks

Create a virtual environment outside this directory. The commands below use a POSIX shell.

```sh
python3 -m venv ../gap-env
../gap-env/bin/python -m pip install -r numerics/requirements.txt
../gap-env/bin/python checks.py
```

For Windows PowerShell use the following commands.

```powershell
py -3.12 -m venv ..\gap-env
..\gap-env\Scripts\python.exe -m pip install -r numerics\requirements.txt
..\gap-env\Scripts\python.exe checks.py
```

The runner launches each requested check with the same Python interpreter and assertions enabled. It compares standard output with the corresponding text record in `numerics/`, treating CRLF and LF as equivalent. A failed assertion or output mismatch causes a nonzero exit. All fourteen records matched on Linux with CPython 3.12.16, SymPy 1.14.0 and mpmath 1.3.0. The script `sh checks.sh` uses the first available system command named `python3` or `python`. The direct interpreter commands above avoid ambiguity.

To see a calculation's output, run its script directly, for example `python3 numerics/check_tailcap.py`. Use a Python interpreter with SymPy for `identities` and mpmath for `singular`. All other checks use the standard library. The reference for `singular` is `results.txt`. All other record names match the check name.

| Check | Article or supplement | Quantity tested |
|---|---|---|
| identities | Section 4, Supplement S4.2 | Thirteen symbolic identities for variance, gap, distance and premium calculations |
| singular | Proposition B.1 | Twenty-four high-precision examples for a continuous quantile |
| ceiling | Section 3.5 | 234 cases with nonconstant slope bounds, including anchored errors |
| extensions | Sections 5.1 and 6.2 | Fifteen variance brackets and 25 direct comparisons of costs |
| grid | Sections 3.2–3.3 | Two orientations and 4,800 budgets for each of two coefficients |
| budget | Proposition 5.1 | 162 exact gap equalities at positive variance tolerance |
| spikes | Supplement S1.1 | Five brackets for a band with infinitely many spikes |
| power | Supplement S1.2 | Ninety budgets, 120 brackets and five Wasserstein orders |
| loading | Sections 6.1–6.2 | 7,920 feasible comparisons and 99 deletions |
| window | Section 6.2 | 280 budgets at or above the upper loading threshold and 72 deletions |
| joint | Theorem 6.1 | 370 budgets and 2,112 feasible comparisons |
| layers | Proposition 6.2 | 36,092 feasible comparisons and multiplier checks |
| small | Supplement S2 | Thirty-two variance brackets in the unit band at the median |
| tailcap | Section 6.3 and Supplement S2 | Two payment variances, both branches of (S2.1) and the deletion expansion at rank 1/3 |

The finite tests evaluate specific constructions. For the rational bracket tests, a sign change and continuity imply the existence of a variance root. A computed endpoint of a bracket can still have a small variance discrepancy. Decimal arithmetic, fitted rates and grids do not prove asymptotic bounds or optimality.

## Three exact-arithmetic suites

Each script uses the Python standard library and prints its own summary. From this directory run

```sh
python3 -I exact/ExactChecks.py
python3 -I exact/TailChecks.py
python3 -I exact/InsuranceChecks.py
```

Compare each output with the same basename and a .txt extension. The first suite checks both examples, rational figure coordinates, the saving at the critical loading and gap-preserving blocks. The second checks the three tail regimes, collapsing tails and four reflected cases. The third checks 14,471 comparisons with supporting multipliers and 48 brackets for compensating deletions. The finite examples do not establish a general bound.

## Lean

See the [coverage table and build instructions](lean/README.md). The project pins Lean and Mathlib to v4.19.0. With Git, elan and a POSIX shell available, run `sh lean/verify.sh`. The first run downloads external packages and the Mathlib cache. The numerical checks and Lean project can be run independently.

The [theorem listing](lean/THEOREMS.txt) and [axiom audit](lean/AUDIT.txt) are outputs of this version. In the normalized positive band, `RankOT.sharp_all_laws` and `RankOT.sharp_ceiling_laws` cover all centered Wasserstein orders including infinity. Search for `RankOT.sharp_law` and `RankOT.uniform_law` for the quadratic supremum and location results. Sections 5 and 6 have partial formal coverage. See Supplement S5 and the [validation record](VALIDATION.txt) for the scope and limits.

## Software provenance

Large language models wrote this software. OpenAI ChatGPT did the main work on the mathematical arguments, the Lean and Python code and the documentation. Numerical suggestions developed with Anthropic Claude informed the choice of test cases. ChatGPT and Google Gemini were also used for testing. No independent expert has reviewed it. This archive contains the project's checks and their outputs. External dependencies are identified by `numerics/requirements.txt`, `lean-toolchain` and `lake-manifest.json` at the top of the repository. They are downloaded separately under their respective terms.
