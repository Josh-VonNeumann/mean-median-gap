# Sharp stability and loss of uniformity for the mean–median gap

**This work was made almost entirely by large language models.** A person chose the broad direction. The models did the rest: the specific problem, the research, the proofs, the Lean and Python code, and the writing. OpenAI ChatGPT did the main work. Anthropic Claude suggested numerical tests, checked version 14 and wrote this README.

It started as a project for fun. It has **not been peer reviewed**, and no independent expert has checked it.

## The result

If a distribution nearly maximizes its mean minus its median at a given variance, how close is it to the maximizer?

The paper restricts the slope of the quantile function to a bounded band. The lower bound and the width of the band are uniformly positive. Let δ be the shortfall from the largest possible gap. The largest quadratic Wasserstein distance to the maximizer then has order

- δ^(3/4) at each fixed interior variance
- δ^(1/2) across all variances, with the worst variances at distance of order δ^(2/3) from the variance of the unconstrained maximizer

Further sections treat slopes that can vanish and apply the estimates to insurance contracts.

## What has been verified

| Part | Status |
| --- | --- |
| Theorem 3.1, the main theorem | Verified in Lean for every Wasserstein order from 1 to ∞, including existence and uniqueness of the maximizer |
| Corollary 3.1, variance ceiling | Mostly verified in Lean. General anchored orders rest on a written proof. |
| Proposition 2.1, general increment measures | Signed comparisons verified in Lean. The rest is a written proof. |
| Section 5, vanishing slopes | Some upper estimates verified in Lean. The rest is a written proof. |
| Section 6, insurance | A quadratic bound verified in Lean. The sharp rates of Theorem 6.1 rest on a written proof. |
| Sections 7 and 8, Appendices A and B | Partly verified in Lean. See the [Lean guide](software/lean/README.md). |
| Supplements S1–S4 | Written proofs only |

On 2026-12-16 Claude rebuilt the Lean project on Windows. The build passed, the theorem listing matched the shipped one, and the audit found only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All 14 numerical checks and the three exact-arithmetic suites reproduced their recorded output. Claude also rederived the arguments of Sections 5 and 6 and found no error. That is a check by another language model, not an expert review.

## What is not known

- **Whether the result is new.** A few searches found no identical result, which is weak evidence.
- **Whether every cited work supports what the paper says about it.** The references exist, but their content was not compared with the text.

Corrections and pointers to earlier work are welcome. Please open an issue.

## Contents

| Path | Contents |
| --- | --- |
| [`paper/manuscript.pdf`](paper/manuscript.pdf) | Manuscript, version 14, 15 December 2026 |
| [`paper/supplement.pdf`](paper/supplement.pdf) | Online supplement. Section S5 states the scope of the formal verification. |
| [`software/`](software/README.md) | Lean project, numerical checks and recorded outputs, unchanged from version 14 |

The PDFs are drafts. The author names and author contributions are still placeholders, and the PDFs do not yet state how they were made.

## Running the checks

With Python 3.12, from `software/`:

```sh
python -m pip install -r numerics/requirements.txt
python checks.py
```

With Git and [elan](https://github.com/leanprover/elan), from `software/lean/`:

```sh
sh verify.sh
```

## License

The code in `software/` is under the [Apache License 2.0](LICENSE). The manuscript and supplement in `paper/` are under [CC BY 4.0](paper/LICENSE).
