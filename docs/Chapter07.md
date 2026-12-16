# Projection-free algorithms

## Offline conditional gradient

[Section 7.3, pp. 126–130](https://arxiv.org/pdf/1909.05207v3#page=148) · [Algorithm 25 and Theorem 7.1](../LeanOCO/Chapter07/Offline.lean) · [Lemma 7.2](../LeanOCO/Chapter07/OfflineRate.lean)

For a convex feasible set of diameter at most $D$, take any feasible comparator $u$ and write $h_t=f(x_t)-f(u)$. With step size $\sigma_t=\min(1,2/t)$ the linear oracle and the smoothness inequality give

$$
h_{t+1}\le (1-\sigma_t)h_t+\frac{\beta D^2}{2}\sigma_t^2.
$$

The first step eliminates the initial gap. After $T\ge 1$ updates, Lemma 7.2 gives

$$
f(x_{T+1})-f(u)\le \frac{2\beta D^2}{T+1}.
$$

**Indexing.** The initial point is $x_1$. The first update gives the bound on $h_2$, which starts the induction.

The proof uses Lemmata's `fwIterates` with the book's schedule. `conditionalGradient_rate_on` takes the supporting-plane and quadratic upper bounds just on the feasible set. `conditionalGradient_rate` derives these inequalities from global convexity and a Lipschitz derivative using Lemmata's calculus lemmas.

## Matrix completion

[Algorithm 26](../LeanOCO/Chapter07/MatrixCompletion.lean) uses a rank-one search. The [loss module](../LeanOCO/Chapter07/MatrixLoss.lean) proves (7.3) for arbitrary rectangular arrays, including a proof of differentiability. For $f(X)=\tfrac12\sum_{(i,j)\in\Omega}(X_{ij}-M_{ij})^2$, the gradient keeps only the observed residuals and is 1-Lipschitz in the Frobenius norm.

The [oracle module](../LeanOCO/Chapter07/MatrixOracle.lean) takes the square feasible set

$$
K=\mathrm{conv}\{k vv^\top:\lVert v\rVert_2=1\},\qquad k\ge 0.
$$

Every member is symmetric and positive semidefinite with trace $k$. A unit maximizer of the Rayleigh form for the negative gradient gives an exact linear oracle. The proof establishes existence in positive dimension. It leaves eigenvector computation and the converse spectral characterization of the hull open.

**Why fixed trace matters.** For $k>0$ the identity direction has cost $k$ at every point of the hull, while zero has cost zero. Lean proves this in `traceHull_zero_beats_atoms`. A PSD trace budget $\mathrm{tr}(X)\le k$ permits zero. For general symmetric matrices the nuclear norm sums absolute eigenvalues, so the trace constraint alone also loses information about signs.

`matrix_step` checks the update for arbitrary step sizes. For the rate we use Algorithm 25's schedule, allowing full steps at the beginning. The bound $D^2\le 2k^2$ then yields $f(X_{T+1})-f(U)\le 4k^2/(T+1)$ for every $U\in K$.

## Online conditional gradient

[Hazan, *Introduction to Online Convex Optimization*, §7.5, pp. 133–136](https://arxiv.org/pdf/1909.05207v3#page=155) · [Lean declarations](../LeanOCO/Chapter07/OnlineConditionalGradient.lean)

### Algorithm 27

Use the book's one-based indexing here. Lean index $t$ corresponds to round $t+1$ in the book. With $g_t$ a subgradient at the current play, define

$$
F_t(z) = \lVert z-x_1\rVert^2 + \eta \sum_{s<t}\langle g_s,z\rangle,\qquad
\eta=\frac{D}{2GT^{3/4}},\qquad \sigma_t=\min\{1,2/\sqrt{t}\}.
$$

Let $v_t$ minimize $\langle \nabla F_t(x_t),v\rangle$ over the domain. The next play is $x_{t+1}=x_t+\sigma_t(v_t-x_t)$. The current gradient enters $F_{t+1}$. In particular the first direction is zero, so the first oracle choice can be any feasible point.

[Algorithm.lean](../LeanOCO/Chapter07/Algorithm.lean) describes every trajectory satisfying this update. [Oracle.lean](../LeanOCO/Chapter07/Oracle.lean) constructs such a trajectory recursively from a fixed linear minimization oracle. Its state consists of the play and the accumulated gradient. Lemmata's derivative of squared distance proves that the direction supplied to its Frank–Wolfe step is the one above.

### Lemma 7.4

Write $y_t\in\arg\min_K F_t$, $m_t=F_t(y_t)$ and $h_t=F_t(x_t)-m_t$. These quantities are used only for the analysis. Constrained optimality and the quadratic expansion imply

$$
F_t(z)-m_t\geq \lVert z-y_t\rVert^2\qquad(z\in K).
$$

The oracle comparison with $y_t$ gives descent on $F_t$. Moving to $F_{t+1}$ adds at most $\eta G\lVert x_{t+1}-y_{t+1}\rVert$. Together these imply the [one-step inequality](../LeanOCO/Chapter07/Progress.lean)

$$
h_{t+1}\leq (1-\sigma_t)h_t+D^2\sigma_t^2+\eta G\sqrt{h_{t+1}}.
$$

**Normalization.** Algorithm 27 uses the full squared norm. Its gradient has Lipschitz constant 2, so the quadratic remainder is bounded by $D^2\sigma_t^2$.

For $\sigma=\sigma_t$, the [learning rate](../LeanOCO/Chapter07/Tuning.lean) satisfies $(\eta G)^2\leq D^2\sigma^3/4$ whenever $t\leq T$. Thus

$$
\eta G\sqrt{h_{t+1}}\leq \frac{\sigma}{4}h_{t+1}+\frac{D^2\sigma^2}{4}.
$$

Starting at $h_1=0$, assume $h_t\leq 2D^2\sigma$. The preceding two displays give

$$
(1-\sigma/4)h_{t+1}\leq 2D^2\sigma(1-3\sigma/8)
\leq (1-\sigma/4)\,2D^2\sigma_{t+1}.
$$

The last step uses [the schedule inequality](../LeanOCO/Chapter07/Schedule.lean) $\sigma_{t+1}\geq\sigma(1-\sigma/8)$. This closes the [induction](../LeanOCO/Chapter07/Tracking.lean).

### Theorem 7.3

For the linearized losses, completing the square gives

$$
m_{t+1}\geq m_t+\eta\langle g_t,y_t\rangle-\eta^2G^2/4.
$$

Sum over rounds and use $m_1=0$ and $m_{T+1}\leq F_{T+1}(u)$. The [approximate-leader comparison](../LeanOCO/Chapter07/Leaders.lean) yields

$$
R_T(u)\leq \sum_{t=1}^T\langle g_t,y_t-u\rangle+G\sum_{t=1}^T\sqrt{h_t}
\leq \frac{D^2}{\eta}+\frac{\eta G^2 T}{4}+G\sum_{t=1}^T\sqrt{h_t}.
$$

[Summing the tracking bound](../LeanOCO/Chapter07/Sums.lean) gives $\sum_t\sqrt{h_t}\le 3DT^{3/4}$. For $T\ge 1$ and $\eta=D/(2GT^{3/4})$, the first two terms together are at most $3DGT^{3/4}$. This suffices for the book’s [Theorem 7.3](../LeanOCO/Chapter07/OnlineConditionalGradient.lean#L113). For every feasible comparator $u$,

$$
R_T(u)\le 8DGT^{3/4}.
$$

### Statement and scope

* The run theorem holds in a real inner product space, for compact convex $K$, $T\geq1$ and positive upper bounds $D,G$. The initial point belongs to $K$. Only the subgradient inequalities and norm bounds at the plays are needed.
* The explicit recursive theorem uses a complete real inner product space and a bounded subgradient selection on $K$. Existence of an oracle follows from compactness. The algorithm is a mathematical definition over real numbers.
* The best-in-hindsight form uses an infimum. It equals the printed minimum when a minimizer exists. The proof bounds regret against every comparator before taking this infimum.
