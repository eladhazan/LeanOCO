[![Online Convex Optimization in Lean — LeanOCO, Elad Hazan](docs/assets/banner.svg)](https://www.ehazan.com/LeanOCO/)

[**Explore the proofs →**](https://www.ehazan.com/LeanOCO/#proofs)  ·  [Book PDF](https://arxiv.org/pdf/1909.05207v3)  ·  [Chapter index](docs/Book.md)  ·  [Proposed corrections](docs/Corrections.md)  ·  [Check the proofs](#check-the-proofs)

<a href="https://mitpress.mit.edu/9780262046985/introduction-to-online-convex-optimization/"><img align="right" width="112" alt="MIT Press second edition" src="https://mit-press-new-us.imgix.net/covers/9780262046985.jpg?auto=format&amp;w=298&amp;dpr=2&amp;q=80"></a>

**What happens when you formalize an optimization textbook?** In Theorem 7.3, the same online conditional gradient algorithm, with the same step sizes, admits a **40% smaller regret bound**. In Theorem 5.6, a single round suffices to disprove the printed bound.

LeanOCO connects Elad Hazan’s *Introduction to Online Convex Optimization* to Lean 4 proofs across **13 chapters**. The [index](docs/Book.md) maps **82 numbered results** and **38 algorithms** to Lean, along with 16 definitions and one example.

<br clear="right">

## What the proofs reveal

| Book | Finding | Details |
| --- | --- | --- |
| [Theorem 7.3](LeanOCO/Chapter07/Oracle.lean#L102) | **Online conditional gradient.** The coefficient of $DGT^{3/4}$ drops from $8$ to $115/24$. | [Derivation](docs/Chapter07.md#theorem-73) |
| [Theorem 5.12](LeanOCO/Chapter05/Full.lean#L165) | **AdaGrad.** The sharp constant is $3/2$ at the stated step size and $\sqrt{2}$ at the step size used in the proof, for both variants. | [Matching bounds](docs/AdaGrad.md) |
| [Theorem 5.8](LeanOCO/Chapter05/FPLSharp.lean#L186) | **Follow the perturbed leader.** The tuned bound $DG\sqrt{L\sigma T}$ is tight at every square horizon. | [Lower bound](docs/FPL.md#matching-lower-bound-at-every-square-horizon) |
| [Theorem 5.6](LeanOCO/Chapter05/MirrorDescent.lean#L220) | **Mirror descent.** With a quadratic regularizer and one linear loss, regret is $1$ while the printed bound gives $1/2$. | [Counterexample and repair](docs/Chapter05.md#theorem-56-and-its-constants) |

The numbering follows the [second edition, arXiv v3](https://arxiv.org/abs/1909.05207v3). Each entry links to the formal statement. Some require extra hypotheses, a corrected bound, or a counterexample. The [chapter notes](docs/Book.md) explain the scope, including how each algorithm is modeled. The index excludes exercises.

## Check the proofs

[![Lean proof checks](https://github.com/eladhazan/LeanOCO/actions/workflows/lean.yml/badge.svg)](https://github.com/eladhazan/LeanOCO/actions/workflows/lean.yml)

Install [Lean via elan](https://lean-lang.org/install/), Git and Bash, then run

```sh
git clone https://github.com/eladhazan/LeanOCO.git
cd LeanOCO
bash scripts/check.sh
```

The [script](scripts/check.sh) fetches the Mathlib cache, builds the project, runs the [axiom audit](Audit.lean) and replays the compiled modules with `leanchecker`. The audit permits only `propext`, `Classical.choice` and `Quot.sound` for public LeanOCO theorems. A proof using `sorry` fails the audit.

<details>
<summary>Inspect Theorem 7.3 in Lean</summary>

```lean
import LeanOCO

open LeanOCO.Chapter07

#check ocg_regret
#print axioms ocg_regret
```

</details>

## Credits

LeanOCO uses Lean 4.35.0, [Mathlib](https://github.com/leanprover-community/mathlib4) and Sebastian Pokutta’s [*Frank–Wolfe: the core*](https://lemmata.iol.berlin/frank-wolfe-core/) in the [Lemmata repository](https://github.com/ZIB-IOL/lemmata). The [pinned sources](lake-manifest.json) supply the linear minimization oracle, Hilbert-space Frank–Wolfe step and derivative of squared distance. The Lemmata entry is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The initial formalization and proof notes were developed with OpenAI Codex. Lean checks the formal statements. See the [proof guide and related work](docs/Index.md) for dependencies and further reading.
