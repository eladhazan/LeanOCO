# Second-order methods

[Chapter 4, pp. 59–66](https://arxiv.org/pdf/1909.05207v3#page=81) · [Lean sources](../LeanOCO/Chapter04)

The notes count from round one. Lean counts from zero. The two algorithms use different consequences of exp-concavity.

## Definition 4.1 and Lemmas 4.2–4.3

[ExpConcave.lean](../LeanOCO/Chapter04/ExpConcave.lean) defines exp-concavity on $K$ by concavity of $x\mapsto e^{-\alpha f(x)}$. For $\alpha>0$ on an open convex set, with first and second derivatives along the lines in the domain, Lean proves the equivalence with

$$
v^\top H(x)v\ge \alpha\langle g(x),v\rangle^2
$$

for every $x$ and $v$. The regret proof uses a separate result on the feasible chord. It applies even at a boundary point $x_t$ if the directional derivative is represented by $g_t$. Given $2\gamma\le\alpha$ and $2\gamma GD\le1$, Lemma 4.3 yields

$$
f_t(x_t)-f_t(u)\le \langle g_t,x_t-u\rangle
-\tfrac{\gamma}{2}\langle g_t,x_t-u\rangle^2.
$$

## Exponentially weighted online optimization

[Algorithm 11 and Theorem 4.4](../LeanOCO/Chapter04/EWOO.lean) use actual volume integrals on a compact convex body of positive volume, with continuous exp-concave losses. The play is the barycenter of the density $w_t(x)=\exp(-\alpha\sum_{s<t} f_s(x))$.

1. [Weighted Jensen](../LeanOCO/Chapter04/Barycenter.lean) proves feasibility and bounds each successive total mass by the previous mass times $\exp(-\alpha f_t(x_t))$.
2. [Volume comparison](../LeanOCO/Chapter04/Volume.lean) gives volume fraction $\delta^d$ to the contraction $u+\delta(K-u)$. There the final weight is at least $(1-\delta)^T w_{T+1}(u)$.
3. Taking logarithms and choosing $\delta=1/T$ gives $(d\log T+2)/\alpha$ for $T\ge 2$. Neither a diameter bound nor a gradient bound enters.

**The first round.** The printed formula needs a horizon restriction. [FirstRound.lean](../LeanOCO/Chapter04/FirstRound.lean) checks a full-dimensional example for $T=1$ and $\alpha=1$. Take the simplex $K=\{x\in\mathbb R^{16}:x\ge0,\ \sum_i x_i\le1\}$. Every feasible play has a coordinate $x_i\le1/16$. For that coordinate choose $f(z)=-\log(1/16+z_i)$. Its exponential transform is affine, and the loss difference relative to $e_i$ is at least $\log(17/2)>2$. Algorithm 11's initial play depends only on the domain and reference measure, so the loss can be fixed in advance.

## Online Newton step

[Algorithm 12](../LeanOCO/Chapter04/Newton.lean) starts at $A_0=\varepsilon I$. At each round it forms $A_t=A_{t-1}+g_tg_t^\top$ **before** computing $y_{t+1}=x_t-\gamma^{-1} A_t^{-1}g_t$ and projecting in the $A_t$ metric. Compactness gives existence of projection. The regret inequalities apply to any trajectory satisfying the minimization rule on a convex set.

[WeightedProjection.lean](../LeanOCO/Chapter04/WeightedProjection.lean) proves the Pythagorean inequality directly from the constrained minimum, including for singular positive semidefinite forms. This also supplies the one-step estimate for full-matrix AdaGrad.

**Lemma 4.6.** The rank-one change in squared distance is exactly $\langle g_t,x_t-u\rangle^2$. The curvature term in Lemma 4.3 cancels it, leaving

$$
2\gamma R_T(u)\le \gamma^2\varepsilon\lVert x_1-u\rVert^2
+\sum_{t=1}^T g_t^\top A_t^{-1}g_t.
$$

[**Lemma 4.7**](../LeanOCO/Chapter04/LogDet.lean) holds for every pair of positive definite matrices, even without the order assumption in the statement. A change of basis and the scalar inequality $\log z\le z-1$ give

$$
\operatorname{tr}(A^{-1}(A-B))\le\log(\det A/\det B).
$$

[Determinant.lean](../LeanOCO/Chapter04/Determinant.lean) applies this twice. Consecutive matrices give a telescoping bound on the leverage sum. Comparing the final matrix with a scalar matrix of equal trace then gives a result in terms of the actual gradients.

**Theorem 4.5.** Let $n\ge1$ be the dimension, $\gamma=\tfrac12\min\{1/(GD),\alpha\}$ and $\varepsilon=1/(\gamma^2D^2)$ with positive $G,D,\alpha$. Assume $\lVert g_t\rVert\le G$ and diameter at most $D$. [NewtonBound.lean](../LeanOCO/Chapter04/NewtonBound.lean) proves, for every horizon,

$$
R_T(u)\le\frac{1}{2\gamma}\left(1+n\log\left(1+\frac{\sum_t\lVert g_t\rVert^2}{n\varepsilon}\right)\right).
$$

For $T\ge4$ this implies the book's $2(1/\alpha+GD)n\log T$. The formalization covers both each fixed comparator and the infimum over the domain.
