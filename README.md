[![Online Convex Optimization in Lean — LeanOCO, Elad Hazan](docs/assets/banner.svg)](https://www.ehazan.com/LeanOCO/)

[**Explore the proofs →**](https://www.ehazan.com/LeanOCO/#proofs)  ·  [Book PDF (arXiv v3)](https://arxiv.org/pdf/1909.05207v3)  ·  [Chapter index](docs/Book.md)  ·  [Verification notes](docs/Corrections.md)  ·  [Check the proofs](#check-the-proofs)

<a href="https://mitpress.mit.edu/9780262046985/introduction-to-online-convex-optimization/"><img align="right" width="112" alt="MIT Press second edition" src="https://mit-press-new-us.imgix.net/covers/9780262046985.jpg?auto=format&amp;w=298&amp;dpr=2&amp;q=80"></a>

**Can one Frank–Wolfe step per round guarantee sublinear regret?** Yes. [Theorem 7.3](LeanOCO/Chapter07/OnlineConditionalGradient.lean#L113) gives a regret bound of $8DGT^{3/4}$ using only one call to a linear minimization oracle per round.

LeanOCO connects Elad Hazan’s *Introduction to Online Convex Optimization* to Lean 4 proofs across **14 chapters**. The [index](docs/Book.md) maps **90 numbered results** and **42 numbered algorithms** to Lean, along with 18 definitions and one numbered example.

<br clear="right">

## Selected proofs

| Book | Finding | Details |
| --- | --- | --- |
| [Theorem 7.3](LeanOCO/Chapter07/OnlineConditionalGradient.lean#L113) | **Online conditional gradient.** The tracking lemma controls the cost of approximating the regularized leader. | [Derivation](docs/Chapter07.md#theorem-73) |
| [Theorem 5.12](LeanOCO/Chapter05/Full.lean#L165) | **AdaGrad.** For both variants, the best fixed normalized learning rate is $1/\sqrt{2}$. | [Matching bounds](docs/AdaGrad.md) |
| [Theorem 5.8](LeanOCO/Chapter05/FPLSharp.lean#L186) | **Follow the perturbed leader.** The tuned bound $DG\sqrt{L\sigma T}$ is tight at every square horizon. | [Lower bound](docs/FPL.md#matching-lower-bound-at-every-square-horizon) |
| [§5.4.1](LeanOCO/Chapter05/Euclidean.lean#L92) | **Mirror descent.** With a quadratic regularizer centered at the initial play and a fixed step, the agile update recovers projected online gradient descent. | [Equivalence](docs/Chapter05.md#quadratic-mirror-descent) |

The index follows the revised manuscript. See [numbering changes](docs/Book.md#numbering-changes) for the corresponding references in [arXiv v3](https://arxiv.org/abs/1909.05207v3). The [chapter notes](docs/Book.md) give the precise hypotheses, the model for each algorithm and any changes to the published statements. The index excludes exercises.

**New in Version 3.0** is [Chapter 14 on online non-convex optimization](docs/Chapter14.md). Theorem 14.6 bounds local regret for time-smoothed gradient descent. Theorem 14.9 bounds expected regret against the best fixed decision with one offline optimization call per round. For Lemma 14.1, Lean checks the approximation-preserving reduction from MAX-CUT. The [proof notes](docs/Chapter14.md#the-max-cut-reduction) identify the external hardness result.

[Chapter 12](docs/Chapter12.md) includes [Algorithm 36](LeanOCO/Chapter12/OneCall.lean#L45) and [Theorem 12.2](LeanOCO/Chapter12/OneCall.lean#L153), which show when one call per round suffices for online boosting. A [two-expert example](docs/Chapter12.md#two-experts-and-independent-copies) illustrates why the timing of the feedback matters. For fixed contexts and losses, [independent copies](LeanOCO/Chapter12/Product.lean#L133) give Theorem 12.5 in expectation.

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

#check IsOCGRun.regret_le
#print axioms IsOCGRun.regret_le
```

</details>

## Credits

LeanOCO uses Lean 4.35.0, [Mathlib](https://github.com/leanprover-community/mathlib4) and Sebastian Pokutta’s [*Frank–Wolfe: the core*](https://lemmata.iol.berlin/frank-wolfe-core/) in the [Lemmata repository](https://github.com/ZIB-IOL/lemmata). The [pinned sources](lake-manifest.json) supply the linear minimization oracle, Hilbert-space Frank–Wolfe step and derivative of squared distance. The Lemmata entry is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The initial formalization and proof notes were developed with OpenAI Codex. Lean checks the formal statements. See the [proof guide and related work](docs/Index.md) for dependencies and further reading.
