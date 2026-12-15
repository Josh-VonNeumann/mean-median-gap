# Separate tests

Claude wrote these scripts on 15 and 16 December 2026 while checking the paper. They start from the statements in the paper and do not use the code in `software/`. Each `.txt` file is the recorded output of the script with the same name.

Passing a finite test does not prove a statement. These tests could have found a counterexample, and they did not.

| Script | What it tests |
| --- | --- |
| `lower_bounds_3.py` | The perturbations in Sections 3.2 and 3.3 on random bands: feasibility, exact variance or gap, budgets and lengths |
| `symbolic.py` | The formulas of Section 4 and Proposition S4.1, and the expansion in Supplement S2.3 |
| `section_5.py` | Proposition 5.1 and the uniform bounds of Section 5 on random competitors, with fitted exponents |
| `theorem_6_1.py` | Theorem 6.1 by numerical optimization over contracts. Uses `insurance_solver.py`. |
| `theorem_6_1_trend.py` | Follows one family from `theorem_6_1.py` to smaller tolerances, and fits exponents for Proposition 6.2 |
| `theorem_7_1.py` | The upper bound in (7.1) in exact rational arithmetic |
| `random_tests.py` | Theorem 8.1, Theorems S1.1 and S1.2, Propositions S2.1 and S4.1 |
| `proposition_b_1.py` | The constants in Proposition B.1 for tolerances down to 10⁻⁸⁰⁰⁰ |

One result needs care. In `theorem_6_1.txt` the largest ratio of the error to the stated scale rises from 0.9 to 1.3 as the tolerance falls. Theorem 6.1 says this ratio is bounded. `theorem_6_1_trend.txt` follows that family to a tolerance of 10⁻⁹. The ratio reaches 1.8, and its increases per decade shrink from 0.30 to about 0.10. This fits slow convergence to a constant, with a correction expected to be of order δ^(1/8). It does not prove a bound. The bound rests on the written proof.

Supplement S3 and the remaining statements were checked only by reading the proofs.

Run them with Python 3.12 and `numpy`, `sympy` and `mpmath`. The two `theorem_6_1` scripts also need `cvxpy`. They and `random_tests.py` take several minutes.
