# Sharp stability and loss of uniformity for the mean–median gap

**Website: <https://josh-vonneumann.github.io/mean-median-gap/>**

**This work was made almost entirely by large language models.** A person, Josh V. Poros (pen name of GitHub user [Josh-VonNeumann](https://github.com/Josh-VonNeumann)), chose the broad direction. The models did the rest: the specific problem, the literature search, the proofs, the Lean and Python code, and the writing. OpenAI ChatGPT did the main work. ChatGPT, Anthropic Claude and Google Gemini were all used for testing. Claude also checked version 14 and prepared this public version and README.

It started as a project for fun. It has **not been peer reviewed**, and no independent expert has checked it.

## The result

If a distribution nearly maximizes its mean minus its median at a given variance, how close is it to the maximizer?

The paper restricts the slope of the quantile function to a bounded band. The lower bound and the width of the band are uniformly positive. Let δ be the shortfall from the largest possible gap. The largest quadratic Wasserstein distance to the maximizer then has order

- δ^(3/4) at each fixed interior variance
- δ^(1/2) across all variances, with the worst variances at distance of order δ^(2/3) from the variance of the unconstrained maximizer

Further sections treat slopes that can vanish and apply the estimates to insurance contracts.

## What has been checked

| Part | Lean proof | Written proof read by Claude |
| --- | --- | --- |
| Proposition 2.1, general increment measures | Signed comparisons only | Yes |
| Theorem 3.1, the main theorem | Yes, in normalized units, for every Wasserstein order from 1 to ∞ | Yes |
| Corollary 3.1, variance ceiling | Yes, except general anchored orders | Yes |
| Section 4, two explicit examples | Yes | Yes |
| Section 5, vanishing slopes | Some upper estimates | Yes |
| Section 6, insurance | A quadratic bound. The sharp rates of Theorem 6.1 are not covered. | Yes |
| Sections 7 and 8, Appendices A and B | Partly. See the [Lean guide](software/lean/README.md). | Yes |
| Supplements S1–S4 | No | Yes |

On 2026-12-16 Claude rebuilt the Lean project on Windows. The build passed, and the audit found only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The 14 numerical checks and three exact-arithmetic suites reproduced their recorded output. Claude also worked through the written proofs and wrote [separate tests](independent-checks/README.md) of many statements. It found no error.

That is one language model checking another. It does not replace review by an expert.

## What is not known

- **Whether the result is new.** The [literature search](paper/literature.md) found no earlier theorem with the same two-sided estimate. The search was limited, so this is weak evidence.
- **Whether every cited work supports what the paper says about it.** The bibliographic details were checked. Only some of the cited statements were compared with their sources.

Corrections and pointers to earlier work are welcome. Please open an issue.

## Contents

| Path | Contents |
| --- | --- |
| [`paper/manuscript.pdf`](paper/manuscript.pdf) | The paper |
| [`paper/supplement.pdf`](paper/supplement.pdf) | Supplement. Section S5 states the scope of the formal verification. |
| [`paper/literature.md`](paper/literature.md) | Notes from the literature search |
| [`software/`](software/README.md) | Lean project, numerical checks and recorded outputs |
| [`independent-checks/`](independent-checks/README.md) | Separate tests written while checking version 14 |

The TeX sources are next to the PDFs. The public version has the same mathematics as version 14 of 15 December 2026. The last section of the paper lists what changed.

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

To build the PDFs, from `paper/`:

```sh
latexmk -pdf manuscript.tex supplement.tex
```

## License

The code in `software/` and `independent-checks/` is under the [Apache License 2.0](LICENSE). Everything in `paper/` is under [CC BY 4.0](paper/LICENSE).
