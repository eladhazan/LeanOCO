# Online non-convex optimization

[Version 3.0 index](Book.md#chapter-14) · [Lean sources](../LeanOCO/Chapter14) · [Verification notes](Corrections.md#chapter-14--online-non-convex-optimization)

What can a stationary point tell us about regret? In the [example in §14.5](../LeanOCO/Chapter14/Local.lean#L465), take the same loss $f_t(x)=1-x^2$ on $[-1,1]$ every round. At zero the gradient vanishes. Starting there, time-smoothed gradient descent stays at zero and incurs zero local regret for every window length. Either endpoint saves one unit of loss per round. The standard regret is $T$.

Theorem 14.6 measures stationarity for recent costs. Theorem 14.9 compares with the best fixed decision in hindsight under an additional assumption on an offline solver.

## The MAX-CUT reduction

[Lemma 14.1](../LeanOCO/Chapter14/MaxCut.lean#L206) uses a finite loop-free graph. Store each undirected edge once and let $A$ be the negative adjacency matrix. Then

$$
q(x)=\sum_{\{i,j\}\in E}\frac{1-x_ix_j}{2}
    =\frac{2\lvert E\rvert+x^\top A x}{4}.
$$

The objective is nonnegative on the box $[-1,1]^d$. At a sign vector it is exactly the number of edges crossing the cut. With the other coordinates fixed, the objective is affine in the remaining coordinate. Choosing the better endpoint in each coordinate produces a cut of size at least $q(x)$.

Lean proves the quadratic identity, equality of the two maxima and transfer of an approximation factor $\rho$ with one solver call and a sweep through the vertices. The theorem `hardness_transfer` makes two premises explicit. The algorithm classes must be closed under this transformation, and the cut algorithms must be unable to guarantee a fraction $16/17+\epsilon$ of the optimum for $0<\epsilon<1/17$. For polynomial-time algorithms the second premise follows from [Håstad’s MAX-CUT hardness theorem, Theorem 8.2](https://johanhastad.se/optimalinap.pdf#page=62) under $\mathrm P\ne\mathrm{NP}$. The external hardness theorem and the bit complexity of the reduction are outside the Lean proof.

## Projected gradients and offline descent

[Definition 14.2 and Lemma 14.7](../LeanOCO/Chapter14/Descent.lean) reuse the [projection theorem from Chapter 2](../LeanOCO/Chapter02/Projection.lean). For a nonempty closed convex set $K$ in a real Hilbert space and $\eta>0$, put

$$
P(x,g)=\frac{x-\Pi_K(x-\eta g)}{\eta}.
$$

For $x\in K$, projection optimality gives $\langle g,P(x,g)\rangle\geq \lVert P(x,g)\rVert^2$. At a fixed $x$, changing the supplied gradient by a vector of norm $r$ changes $P$ by at most $r$. On the full space $P(x,g)=g$.

**Algorithm 40 and Theorem 14.3.** The [upper quadratic model](../LeanOCO/Chapter02/Descent.lean) at a point $x$ bounds the objective at any feasible $y$ by $f(x)+\langle g(x),y-x\rangle+\beta\lVert y-x\rVert^2/2$. For unconstrained descent with step $1/\beta$, $\beta>0$, and $\lvert f\rvert\le M$, the expected squared gradient norm at a uniformly selected iterate is at most $4M\beta/T$. The random index ranges over the $T$ points just before an update. The argument needs no minimizer.

## Local regret

[Definitions and results for the moving window](../LeanOCO/Chapter14/Local.lean) use a positive integer $w\le T$. The cost at each nonpositive index is zero. In Lean, the prediction at index $t$ precedes observation of cost $t+1$. In the book’s one-based notation,

$$
F_t=\frac1w\sum_{i=0}^{w-1}f_{t-i},
\qquad
R_{\eta,w}(T)=\sum_{t=1}^T\lVert P(x_t,\nabla F_t(x_t))\rVert^2 .
$$

**Definition 14.4 and Proposition 14.5.** For any realized trajectory, sampling a round uniformly gives mean squared projected gradient $R_{\eta,w}(T)/T$.

**Algorithm 41 and Lemma 14.8.** After observing cost $t$, run projected descent on $F_t$ from $x_t$ until the projected gradient norm is at most $\delta/w$. The first such iterate is $x_{t+1}$. Assume the individual costs satisfy the upper quadratic model with $\beta>0$, $\lvert f_t\rvert\le M$ and $\lVert\nabla f_t\rVert\le G$ on $K$. For $\delta>0$ and $0<\eta<2/\beta$, every step decreases $F_t$ by at least $(\eta-\beta\eta^2/2)\delta^2/w^2$. The lower bound $-M$ forces termination.

**Theorem 14.6.** The identity $F_t-F_{t-1}=(f_t-f_{t-w})/w$ bounds the gradient change by $2G/w$ and the change in value by $2M/w$. The former controls local regret. The latter lets us sum the per-step decrease over all rounds, including the updates after observing $f_T$. For the total number $\tau$ of projected steps,

$$
R_{\eta,w}(T)\le(\delta+2G)^2\frac{T}{w^2},
\qquad
\tau\le\frac{M(2Tw+w^2)}{\delta^2(\eta-\beta\eta^2/2)} .
$$

For $G>0$, the choices $\eta=1/\beta$ and $\delta=G$ give $9G^2T/w^2$ and $6M\beta Tw/G^2$, respectively. The local regret bound is sublinear in $T$ when $w$ grows with the horizon.

## Standard regret with an offline oracle

[Algorithm 42](../LeanOCO/Chapter14/Oracle.lean#L168) and [Theorem 14.9](../LeanOCO/Chapter14/Oracle.lean#L133) allow a nonempty compact set $K\subseteq\mathbb R^d$ of diameter at most $D$ and a fixed sequence of $G$-Lipschitz losses, $G>0$. Both $K$ and the losses may be non-convex. Let $L_t=\sum_{s=1}^t f_s$. With a standard Gaussian $g_t$ and $\sigma=2G\sqrt T$, the oracle must return a feasible decision satisfying

$$
L_{t-1}(x_t)-\sigma\langle g_t,x_t\rangle
\le \min_{u\in K}\big(L_{t-1}(u)-\sigma\langle g_t,u\rangle\big)+\epsilon_t.
$$

The tolerance applies to the entire perturbed sum. The [update](../LeanOCO/Chapter14/Oracle.lean#L168) makes one call per round using [only past losses](../LeanOCO/Chapter14/Oracle.lean#L172). Lean checks that [the resulting plays satisfy the oracle condition](../LeanOCO/Chapter14/Oracle.lean#L183). The oracle guarantee is a hypothesis on the training procedure. A small gradient alone cannot certify it. [The product measure on the Gaussian draws](../LeanOCO/Chapter14/Noise.lean#L33) models fresh randomness at each round. Measurability of each decision as a function of the draw and compactness give integrable costs.

[The comparison in (14.4)](../LeanOCO/Chapter14/Comparison.lean#L86) evaluates two perturbed objectives at the current decision and the leader that also knows the current cost. Interchanging the two points yields an absolute inner product. Its [Gaussian expectation](../LeanOCO/Chapter14/Gaussian.lean#L126) bounds the difference in losses. The [potential estimates](../LeanOCO/Chapter14/Potential.lean#L195) bound the cost of increasing the perturbation scale using the Gaussian width $\mathbb E\max_{u\in K}\langle g,u\rangle\le D\sqrt d/2$. The remaining potentials telescope, giving

$$
\mathbb E\sum_{t=1}^T f_t(x_t)-\min_{u\in K}L_T(u)
\le 2GD\sqrt{dT}+\sum_{t=1}^T\epsilon_t.
$$

Why perturb the objective? On $[-1,1]$, alternate between $x$ and $-x$ and break ties in favor of $1$. For even $T$, [unperturbed follow-the-leader incurs regret $T$](../LeanOCO/Chapter14/Alternating.lean#L77).

For the training example, the stochastic gradient is [unbiased for a fixed perturbation](../LeanOCO/Chapter14/Training.lean#L59). An [error in the average objective](../LeanOCO/Chapter14/Training.lean#L67) must be multiplied by the number of examples to obtain the error in the sum. If $\\epsilon_t\\le 1/\\sqrt{t}$ for that sum, the [cumulative error is at most $2\\sqrt T$](../LeanOCO/Chapter14/Oracle.lean#L195).

## Exercises

**[Exercise 1](../LeanOCO/Chapter14/Local.lean#L172).** Proposition 14.5 follows by averaging the squared projected gradient over all $T$ rounds.

**[Exercise 2](../LeanOCO/Chapter14/LowerBound.lean#L239).** For $f_t(x)=(x-\sigma_t)^2/2$ on $[-1,1]$ with $\sigma_t\in\{-1,1\}$ and $\eta=1$, [the update stays in the interval](../LeanOCO/Chapter14/LowerBound.lean#L96). Pair each sign sequence with the one obtained by reversing the current sign. The learner has seen the same history in both cases. The two projected gradients differ by $2/w$, so the average of their squares is at least $1/w^2$. For every measurable online learner, averaging over the signs and the learner’s independent random seed yields a fixed sequence with expected local regret at least $T/w^2$.

**[Exercise 3](../LeanOCO/Chapter14/Oracle.lean#L151).** For $N$ candidate weight vectors, the [Gaussian width bound](../LeanOCO/Chapter14/Finite.lean#L102) is $D\sqrt{2\ln N}$. With an exact oracle, the [regret estimate in terms of width](../LeanOCO/Chapter14/Oracle.lean#L117) gives $4GD\sqrt{2T\ln N}$, independent of the number of weights per network.

## References

The local regret approach is due to [Hazan, Singh and Zhang](https://proceedings.mlr.press/v70/hazan17a.html). For the oracle approach see [Agarwal, Gonen and Hazan](https://proceedings.mlr.press/v99/agarwal19a.html) and [Suggala and Netrapalli](https://proceedings.mlr.press/v117/suggala20a.html). The Gaussian comparison in the chapter uses [Maurer’s vector contraction argument](https://arxiv.org/abs/1605.00251).
