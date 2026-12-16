# LeanOCO

[![Lean](https://github.com/eladhazan/LeanOCO/actions/workflows/lean.yml/badge.svg)](https://github.com/eladhazan/LeanOCO/actions/workflows/lean.yml)

A Lean 4 companion to Elad Hazan’s [*Introduction to Online Convex Optimization*](https://arxiv.org/abs/1909.05207v3).

[Book index](docs/Book.md) · [Proof guide and related work](docs/Index.md) · [Statement checks and proposed corrections](docs/Corrections.md) · [Axiom audit](Audit.lean)

The [numbered index](docs/Book.md) covers all 13 chapters. It links the book's 82 numbered mathematical results, 16 definitions, one example and 38 algorithms to the Lean sources. Some entries give a corrected statement, a counterexample, or a proof for a more specific model. Read the chapter notes for the assumptions. The numbered guide excludes exercises. The chapter notes identify selected exercises and extensions.

## Chapter 1 · Learning from expert advice

[Weighted majority](docs/Chapter01.md) and its randomized variant share a single probability update. The deterministic bound follows because at least half the probability mass is wrong when the weighted vote errs. [Hedge](LeanOCO/Chapter01/Experts.lean) reuses the Chapter 5 update and the Chapter 6 potential inequality, giving $\eta/2$ on the second moment for nonnegative losses.

## Chapters 2–3 · First-order methods

[Chapter 2](docs/Chapter02.md) covers Theorems and Lemmas 2.1–2.10, including counterexamples and corrected statements for Lemmas 2.5 and 2.9. [Chapter 3](docs/Chapter03.md) has checked versions of all four theorems.

| Topic | Bound | Scope |
| --- | --- | --- |
| [Online gradient descent](LeanOCO/Chapter03/OGD.lean) | $3GD\sqrt T/2$ | Convex losses |
| [Lower bound](LeanOCO/Chapter03/MeasureLowerBound.lean) | $DG\sqrt T/(2\sqrt 3)$ | Independent fair signs, with arbitrary independent learner randomness |
| [Logarithmic regret](LeanOCO/Chapter03/OGD.lean) | $G^2(1+\log T)/(2\alpha)$ | Strongly convex losses |
| [Stochastic gradient descent](LeanOCO/Chapter03/MeasureSGD.lean) | $3GD/(2\sqrt T)$ | Expected excess loss on general probability spaces |

## Chapter 4 · Second-order methods

[Online Newton step](LeanOCO/Chapter04/NewtonBound.lean) attains $2(1/\alpha+GD)n\log T$ for $T\ge4$. The proof also bounds regret in terms of the realized sum of squared gradients. [Exponentially weighted online optimization](LeanOCO/Chapter04/EWOO.lean) gives $(n\log T+2)/\alpha$ for $T\ge2$ via integration over a convex body. The [chapter notes](docs/Chapter04.md) give the precise domain and differentiability assumptions.

## Chapter 5 · Regularization

[Sections 5.1–5.4](docs/Chapter05.md) cover Bregman projections, local Hessian norms, regularized follow the leader, mirror descent and exponentiated gradient.

**A one-round test of Theorem 5.6.** On $[-1,1]$, take $R(x)=x^2/2$, $f_1(x)=x$ and $\eta=1$. The learner plays zero and the best comparator is $-1$. The regret is $1$, while the displayed bound gives $1/2$. Lean verifies [both counterexamples and corrected estimates](docs/Chapter05.md#theorem-56-and-its-constants). The direction of the Bregman divergence matters for the general statement.

### The sharp constant in follow the perturbed leader

[Section 5.5](docs/FPL.md) proves $DG\sqrt{L\sigma T}$ for the mean leader and in expectation for the sampled linear leader at the tuned step. Here $G$ is the gradient bound in the dual norm. For every $T=m^2$, one fixed sequence forces at least this much regret for every constant learning rate. The construction uses uniform noise on an interval and slopes in $\{-1,1\}$. The notes also cover the exponential perturbation algorithm for experts.

### The sharp constant in AdaGrad

[Section 5.6](docs/AdaGrad.md) proves a matching upper and lower bound for both diagonal and full-matrix AdaGrad. Write $D_*$ for the relevant diameter. At $\eta=\rho D_*$ the exact uniform coefficient multiplying $D_*\operatorname{tr}(H_T)$ is $\rho+1/(2\rho)$. It is $3/2$ at the learning rate in the statement of Theorem 5.12 and $\sqrt 2$ at the rate in its proof. A [649-round example](docs/AdaGrad.md#a-finite-counterexample) separates the two constants even in one dimension.

## Chapter 6 · Bandit convex optimization

[Algorithms 20–24](docs/Chapter06.md) cover multiarmed bandits, the first-order reduction, FKM and SCRiBLe. The proofs include the uniform-sphere gradient identity for every continuous loss in positive finite dimension. SCRiBLe's regret bound applies to runs with fresh uniform directions and integrable losses and pairings.

* [EXP3](LeanOCO/Chapter06/Exp3.lean) gives $\tfrac32\sqrt{Tn\log n}$ at the book's step and $\sqrt{2Tn\log n}$ after tuning.
* [Ellipsoid sampling](docs/Chapter06.md#correction-to-corollary-68) needs the inverse transpose for general maps. A quarter turn in the plane reverses the printed estimate.
* [FKM](docs/Chapter06.md#fkm-and-theorem-69) gives $[nD+(3+D)G]T^{3/4}$. With a small affine loss, the printed expression gives 36 and the actual regret is at least 46.

## Chapter 7 · Projection-free algorithms

All four numbered theorem and lemma statements have checked versions. [Proof notes](docs/Chapter07.md) describe the indexing and domain assumptions.

* **Offline Frank–Wolfe.** [Theorem 7.1](LeanOCO/Chapter07/Offline.lean) uses the book's step sizes and Lemmata's iterates. After $T\ge 1$ updates, the gap is at most $2\beta D^2/(T+1)$. [Lemma 7.2](LeanOCO/Chapter07/OfflineRate.lean) explains why the bound starts after the first update.
* **Matrix completion.** [Algorithm 26](LeanOCO/Chapter07/MatrixCompletion.lean) uses a rank-one oracle on the convex hull of PSD atoms of trace $k$. Lean proves the masked gradient formula, feasibility and an error bound of $4k^2/(T+1)$.

### Online conditional gradient

Algorithm 27 in §7.5 takes one Frank–Wolfe step per round on a regularized sum of earlier linear losses. How closely can that single step track the exact minimizer as the objective changes?

For a nonempty compact convex domain of diameter at most $D$, subgradients bounded by $G$, and $D,G>0$, the formalization gives the following bound for Algorithm 27 at every horizon $T\geq 1$.

$$
\sum_{t=1}^T f_t(x_t) - \inf_{u\in K}\sum_{t=1}^T f_t(u)
\leq \frac{115}{24} D G T^{3/4}.
$$

Theorem 7.3 in the book gives the constant $8$. The proof here keeps the algorithm and step sizes unchanged. It uses the exact quadratic expansion and compares the plays directly with regularized leaders on the linearized losses.

| Book item | Checked Lean declaration |
| --- | --- |
| Algorithm 27 | [`ocg` and `ocg_isRun`](LeanOCO/Chapter07/Oracle.lean) construct the plays from a linear oracle and verify the update rule. |
| Lemma 7.4 | [`IsOCGRun.tracking`](LeanOCO/Chapter07/OnlineConditionalGradient.lean) controls the gap to the exact leader after each round. |
| Theorem 7.3 | [`IsOCGRun.regret_le` and `IsOCGRun.regret_le_sharp`](LeanOCO/Chapter07/OnlineConditionalGradient.lean) prove the printed and strengthened bounds for every comparator and every minimizing tie choice. |
| Best in hindsight | [`ocg_regret`](LeanOCO/Chapter07/Oracle.lean) proves the stronger bound for the recursive algorithm, with the exponent written as a real power. |

## Chapters 8–13 · Games, learning and approachability

| Chapter | Main results and scope |
| --- | --- |
| [8 · Games, duality and regret](docs/Chapter08.md) | Linear programming duality via Farkas's lemma. Exponential weights against best responses gives exact minimax by compactness, with finite-time gap $\sqrt{2\log n/T}$. |
| [9 · Generalization](docs/Chapter09.md) | No free lunch, finite-class PAC learning, online-to-batch conversion, Azuma's inequality and sample compression. The supervised learning proofs use finite example laws. Azuma’s inequality holds on general probability spaces. |
| [10 · Changing environments](docs/Chapter10.md) | Dynamic regret, Fixed Share and three history algorithms. Dyadic pruning retains logarithmically many active learners. |
| [11 · Boosting](docs/Chapter11.md) | A margin proof for the unweighted vote, exponential weights, AdaBoost and a finite-domain weak-to-strong learning guarantee. |
| [12 · Online boosting](docs/Chapter12.md) | Regret for a cascade of weak learners, ball smoothing with a revised radius, and a dimension-independent bound from Moreau smoothing. |
| [13 · Blackwell approachability](docs/Chapter13.md) | Approachability and both reductions for continuous separately affine games. A centered lift gives a diameter bound. |

The [statement checks](docs/Corrections.md) include small examples to test the hypotheses. For instance, for $U(x,y)=(x-y)^2$ on the unit interval, every column has a response with payoff zero. Yet an opponent can keep every payoff at least $1/4$ against a causal strategy. The [Lean construction](LeanOCO/Chapter13/VectorGame.lean) explains why continuity alone cannot suffice for Theorem 13.4.

## Check the proofs

Install [Lean via elan](https://lean-lang.org/install/), Git and Bash, then run

```sh
git clone https://github.com/eladhazan/LeanOCO.git
cd LeanOCO
bash scripts/check.sh
```

This downloads the required Mathlib cache, runs `lake build` and checks the public theorems under `LeanOCO` for unexpected axioms. The allowlist is `propext`, `Classical.choice` and `Quot.sound`. In particular, a proof using `sorry` fails the audit. Finally, `leanchecker` replays each compiled LeanOCO module in the Lean kernel against its imports.

To inspect the statements in a Lean file in this project, use

```lean
import LeanOCO

open LeanOCO.Chapter07

#check LeanOCO.Chapter01.hedge_second_order
#check LeanOCO.Chapter03.sgd_bound_best
#check LeanOCO.Chapter05.printed_bound_counterexample
#check IsOCGRun.tracking
#check ocg_regret
#check LeanOCO.Chapter08.minimax_eq
#check LeanOCO.Chapter13.blackwell
#print axioms ocg_regret
```

## Dependencies and credit

LeanOCO uses Lean 4.35.0, [Mathlib](https://github.com/leanprover-community/mathlib4) and Sebastian Pokutta’s [*Frank–Wolfe: the core*](https://lemmata.iol.berlin/frank-wolfe-core/) in the [Lemmata repository](https://github.com/ZIB-IOL/lemmata). The [pinned sources](lake-manifest.json) supply the linear minimization oracle, Hilbert-space Frank–Wolfe step and derivative of squared distance. The Lemmata entry is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The initial formalization and proof notes were developed with OpenAI Codex. Lean checks the formal statements. The [book index](docs/Book.md) links each result to its assumptions and proof notes.
