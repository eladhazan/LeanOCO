# Statement checks for the OCO book

These are proposed edits to [arXiv:1909.05207v3](https://arxiv.org/pdf/1909.05207v3). Each link leads to the argument, formal assumptions and relevant Lean proofs. The book itself is unchanged.

## Corrections that affect a bound

| Book location | What fails | Suggested revision |
| --- | --- | --- |
| [Lemma 2.5](Chapter02.md), p. 25 | The full average of Polyak gaps need not decay geometrically. | Use the best iterate in Theorem 2.3. Give the geometric estimate for the final iterate. |
| [Algorithm 6 and Lemma 2.9](Chapter02.md#algorithm-6-and-lemma-29), pp. 31–32 | The step $\delta$ can give error at least $1/(2048\sqrt T)$ on a fixed one-dimensional problem. | Keep the radius. Set the step to $\delta/(dG)$, the reciprocal of the smoothness bound. |
| [Theorem 4.4](Chapter04.md#exponentially-weighted-online-optimization), p. 61 | At $T=1$ a continuous exp-concave loss on a 16-dimensional simplex violates the display. | Require $T\ge2$ for the printed formula and positive volume for the integral algorithm. |
| [Theorem 5.6](Chapter05.md#theorem-56-and-its-constants), pp. 79–81 | A quadratic regularizer and one linear loss violate both the fixed and tuned estimates. | Use the full initialization term $\Delta R/\eta$. Use $\eta/2$ on the squared dual norms with curvature from $B_R(x_{t+1},x_t)$, or $2\eta$ with the order in §5.1. |
| [Theorem 5.8](FPL.md), p. 85 | The optimized expression puts $L$ outside the square root. Uniform noise on $[-100,0)$ violates it in one round. | Optimizing the printed fixed-step bound gives $2DG\sqrt{L\sigma T}$. The interpolation proof gives the sharp $DG\sqrt{L\sigma T}$ at its own step. |
| [Theorem 5.12](AdaGrad.md#suggested-correction-to-theorem-512), pp. 93–95 | At the stated learning rate the exact coefficient is $3/2$. | Use $D_*/\sqrt{2}$ as in the proof to retain $\sqrt 2$. Here $D_*$ is the diameter for the chosen variant. |
| [Corollary 6.8](Chapter06.md#correction-to-corollary-68), p. 111 | A quarter turn makes the proposed estimator point opposite to the true gradient. | Replace the inverse by the inverse transpose. The two coincide for symmetric matrices. |
| [Theorem 6.9](Chapter06.md#an-affine-loss-repeated-every-round), pp. 113–114 | The displayed bound gives 36 on an instance with regret at least 46. | Keep the printed parameters and use $[nD+(3+D)G]T^{3/4}$, or normalize $G,D\ge1$ for the original coefficient. |

## Assumptions and proof details

| Book location | Clarification |
| --- | --- |
| [Theorem 2.6 and Lemma 2.7](Chapter02.md#theorem-26-and-lemma-27) | A feasible chord gives a uniform contraction. A separate telescoping argument preserves the printed step in Algorithm 5. |
| [§5.5 and Algorithm 17](FPL.md), pp. 84–88 | In the stated integral convention the unit interval has $L=2$. Use the same noise sign for initialization and later plays. After observing the current loss, update the next play. |
| [AdaGrad comparison class](AdaGrad.md#singular-metrics-and-the-comparison-class) | Require the comparator range to contain all gradients. Otherwise the zero pseudoinverse makes the optimum zero. The diagonal optimum uses the trace of the diagonal square root. |
| [Lemma 6.1](Chapter06.md#multiarmed-bandits), pp. 103–105 | Cap the exploration probability at one for $T<n^2$. The proof uses the conditional second moment with a fixed horizon-dependent step. |
| [Algorithm 24 and Theorem 6.13](Chapter06.md#self-concordance-and-scrible), pp. 117–119 | Contract toward the analytic center. Use directional optimality for constrained leaders, whose gradients need not vanish. |
| [Theorem 7.1 and Lemma 7.2](Chapter07.md#offline-conditional-gradient) | Start the bound at the second iterate, after the first update. The starting gap is unrestricted. |
| [Algorithm 26](Chapter07.md#matrix-completion) | The checked rank-one rule is for the convex hull of positive semidefinite atoms of fixed trace. With a trace budget the zero matrix can improve on every fixed-trace atom. |
| [Lemma 7.4](Chapter07.md#lemma-74) | Use the full quadratic remainder for the unhalved squared norm. The tracking conclusion and Theorem 7.3 survive this change. |
