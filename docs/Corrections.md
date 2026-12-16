# Reading notes for the OCO book · arXiv v3

Page references and comparisons here refer specifically to [arXiv:1909.05207v3](https://arxiv.org/pdf/1909.05207v3). For the statements used in Lean, see the [proof index](Book.md). The tables distinguish changes to a bound from clarifications of the hypotheses or the starting round.

## Horizon and indexing conventions

| Book location | Scope of the guarantee |
| --- | --- |
| [Theorem 4.4](Chapter04.md#exponentially-weighted-online-optimization) | The volume argument uses T > 1 and a convex body of positive volume. |
| [Theorem 4.5](Chapter04.md#online-newton-step) | For T ≥ 4 the logarithmic estimate holds with the stated coefficient. The bound in terms of the observed gradients holds at every horizon. |
| [Theorem 7.1 and Lemma 7.2](Chapter07.md#offline-conditional-gradient) | The initial iterate is the first point. The guarantee starts after one update. |

## Differences in bounds and step sizes

| Book location | Point to check in arXiv v3 | Formulation used in the proofs |
| --- | --- | --- |
| [Lemma 2.5](Chapter02.md), p. 25 | The geometric rate applies to the last iterate. The full average still includes a contribution from the initial gap. | Use the best iterate in Theorem 2.3. Give the geometric estimate for the final iterate. |
| [Algorithm 6 and Lemma 2.9](Chapter02.md#algorithm-6-and-lemma-29), pp. 31–32 | The step $\delta$ can give error at least $1/(2048\sqrt T)$ on a fixed one-dimensional problem. | Keep the radius. Set the step to $\delta/(dG)$, the reciprocal of the smoothness bound. |
| [Theorem 5.6](Chapter05.md#theorem-56-and-its-constants), pp. 79–81 | The projection step needs the movement term and the full initial divergence. | Use the full initialization term $\Delta R/\eta$. Use $\eta/2$ on the squared dual norms with curvature from $B_R(x_{t+1},x_t)$, or $2\eta$ with the order in §5.1. |
| [Theorem 5.8](FPL.md), p. 85 | The optimized expression puts $L$ outside the square root. Uniform noise on $[-100,0)$ violates it in one round. | Optimizing the printed fixed-step bound gives $2DG\sqrt{L\sigma T}$. The interpolation proof gives the sharp $DG\sqrt{L\sigma T}$ at its own step. |
| [Theorem 5.12](AdaGrad.md#suggested-correction-to-theorem-512), pp. 93–95 | At the stated learning rate the exact coefficient is $3/2$. | Use $D_{\ast}/\sqrt{2}$ as in the proof to retain $\sqrt 2$. Here $D_{\ast}$ is the diameter for the chosen variant. |
| [Corollary 6.8](Chapter06.md#correction-to-corollary-68), p. 111 | A quarter turn makes the proposed estimator point opposite to the true gradient. | Replace the inverse by the inverse transpose. The two coincide for symmetric matrices. |
| [Theorem 6.9](Chapter06.md#an-affine-loss-repeated-every-round), pp. 113–114 | The displayed bound gives 36 on an instance with regret at least 46. | Keep the printed parameters and use $[nD+(3+D)G]T^{3/4}$, or normalize $G,D\ge1$ for the original coefficient. |

## Games, learning and approachability

| Book location | Point to check | Formulation used in the proofs |
| --- | --- | --- |
| [Theorem 8.1](Chapter08.md) | A primal LP and its dual can both be infeasible. Take $A=0$, $b=1$ and $c=-1$ in one dimension. | Include this case. If both are feasible, the two attained values agree. |
| [Equation (9.2)](Chapter09.md) | A centered increment can have unequal tails. Take $+1$ with probability $1/3$ and $-1/2$ otherwise, at threshold $3/4$. | Use separate one-sided estimates, then add them for a two-sided estimate. |
| [Proposition 10.8](Chapter10.md) | On round two with all losses zero the printed logarithmic correction makes the right side strictly negative. | For a continuing expert add $\log(t/(t-1))$ to the change in log posterior. |
| [Lemma 12.3](Chapter12.md) | With $K=\{0\}$, $f(x)=\lVert x\rVert$ and $G=\kappa=1$, smoothing at the origin gives $2d\delta/(d+1)>\delta$ for $d>1$. A small ball of positive radius works too. | Include the distance penalty when bounding the error. The general upper bound on $K$ is $(G+\kappa)d\delta/(d+1)$. |
| [Theorem 13.4 and Lemma 13.6](Chapter13.md) | For $U(x,y)=(x-y)^2$ on $[0,1]$ every column admits a zero response, yet a causal learner can be forced to incur at least $1/4$ every round. | Specify the payoff structure. Continuous, separately affine payoffs suffice on the compact convex sets used here. |
| [Lemma 13.8 and Theorem 13.9](Chapter13.md) | The diameter does not control the norm of the uncentered lift. The interval $[2,3]$ gives a counterexample. | Use a radius bound or center the lift at any feasible point. |

## Assumptions and proof details

| Book location | Clarification |
| --- | --- |
| [Theorem 1.2](Chapter01.md) | Require at least two experts for the strict deterministic estimate. With one perfect expert both sides equal zero. |
| [Theorem 2.6 and Lemma 2.7](Chapter02.md#theorem-26-and-lemma-27) | A feasible chord gives a uniform contraction. A separate telescoping argument preserves the printed step in Algorithm 5. |
| [§5.5 and Algorithm 17](FPL.md), pp. 84–88 | In the stated integral convention the unit interval has $L=2$. Use the same noise sign for initialization and later plays. After observing the current loss, update the next play. |
| [AdaGrad comparison class](AdaGrad.md#singular-metrics-and-the-comparison-class) | Require the comparator range to contain all gradients. Otherwise the zero pseudoinverse makes the optimum zero. The diagonal optimum uses the trace of the diagonal square root. |
| [Lemma 6.1](Chapter06.md#multiarmed-bandits), pp. 103–105 | Cap the exploration probability at one for $T<n^2$. The proof uses the conditional second moment with a fixed horizon-dependent step. |
| [Algorithm 24 and Theorem 6.13](Chapter06.md#self-concordance-and-scrible), pp. 117–119 | Contract toward the analytic center. Use directional optimality for constrained leaders, whose gradients need not vanish. |
| [Algorithm 26](Chapter07.md#matrix-completion) | The checked rank-one rule is for the convex hull of positive semidefinite atoms of fixed trace. With a trace budget the zero matrix can improve on every fixed-trace atom. |
| [Lemma 7.4](Chapter07.md#lemma-74) | Use the full quadratic remainder for the unhalved squared norm. The tracking conclusion and Theorem 7.3 survive this change. |
| [Algorithm 28](Chapter08.md) | Normalize the next row distribution by summing $p_t(k)\exp(-\eta A_{k j_t})$ over $k$. The probability in the denominator must use the summation index. |
| [Theorem 9.5](Chapter09.md) | Allocate $\epsilon/2$ each to regret per round and sampling error to obtain total error $\epsilon$. |
| [Theorem 9.9](Chapter09.md) | A reconstruction using at most $k$ distinct training points leaves at least $T-k$ independent checks for each fixed tuple of indices. Use $T-k$ in the denominator before simplifying the bound. |
| [Theorem 10.3](Chapter10.md) | Apply the probability floor to the mixed weights after sharing. The raw exponential posterior can be arbitrarily small. |
| [Algorithms 34–35](Chapter11.md) | Weak error equal to $1/2-\gamma$ counts as success. If a round of AdaBoost has zero error, return its classifier before forming the logarithm. |
| [Theorem 12.4](Chapter12.md) | The verified choice $\delta=2D/(\gamma\sqrt N)$ gives the stated dependence on $\gamma$. The smoothing argument at the printed radius leaves an additional factor $1/\sqrt\gamma$. Whether the printed radius suffices remains open here. |
| [Algorithm 37](Chapter13.md) | Select the current direction from past losses, play its response, then use the observed payoff to form the current loss. |
