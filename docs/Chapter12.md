# Online boosting

[Chapter 12, pp. 195–205](https://arxiv.org/pdf/1909.05207v3#page=217) · [Weak learners](../LeanOCO/Chapter12/Weak.lean) · [Smooth regret](../LeanOCO/Chapter12/Regret.lean) · [Extension](../LeanOCO/Chapter12/Extension.lean) · [Algorithm 36](../LeanOCO/Chapter12/Boost.lean) · [Moreau smoothing](../LeanOCO/Chapter12/Moreau.lean)

## From a weak learner to a mixture of policies

For binary predictions the loss is $-y_t h(a_t)$, so minimizing loss maximizes correlation. Allowing $y_t\in[-1,1]$ accommodates linear feedback of varying magnitude.

In Definition 12.1, a weak learner compares its cumulative linear loss with a weighted combination of the loss of any policy in $H$ and the loss of a baseline $c\in K$, with weights $\gamma$ and $1-\gamma$ and additive regret $R$. The book takes $0<\gamma\le 1$ and uses the center of mass. The analysis below only requires $\gamma>0$. `IsWeak` permits any common baseline and expresses the unit range condition via pairwise differences on $K$. `IsWeak.compete_hull` extends the guarantee to every $h\in\mathrm{conv}(H)$, with the same mixture weights across contexts. This formulation also covers classes without an attaining minimizer.

The cascade in Algorithm 36 starts at $c$ and uses the update

$$
x_t^i=(1-\eta_i)x_t^{i-1}+\eta_i\left(c+\frac{W^i(a_t)-c}{\gamma}\right),
\qquad \eta_i=\min(1,2/i).
$$

Setting $c=0$ gives the book's rescaling. Each learner sees the current context and only earlier feedback. `cascade_causal` proves that changing current or future losses cannot change the current prediction. For proxy gradients of norm at most $L>0$ and decision set diameter at most $D>0$, the feedback is divided by $LD$ to meet the unit range requirement. This normalization matters for learners whose behavior depends on loss scale.

For $N\ge 1$ learners and proxies $F_t$ with supporting planes and quadratic upper models of curvature $\beta$, `smooth_regret` proves Lemma 12.5

$$
\sum_{t=1}^T\big(F_t(x_t^N)-F_t(h(a_t))\big)
\le \frac{2\beta D^2 T}{\gamma^2 N}+\frac{LD}{\gamma}R.
$$

The proof subtracts $LDR/\gamma$ from the cumulative gap and applies [Lemma 7.2](../LeanOCO/Chapter07/OfflineRate.lean) over the $N$ stages.

## Ball smoothing and the projection step

Definition 12.2 averages $f+\kappa\,\mathrm{dist}(\cdot,K)$ over a ball of radius $\delta$. Write $F$ for this average. We assume a globally convex $G$-Lipschitz loss and a nonempty closed convex decision set in dimension $d\ge 1$.

**Lemma 12.3.** For $\kappa=G$ the penalized loss is $2G$-Lipschitz and agrees with $f$ on $K$. Applying the ball smoothing bound from [Chapter 2](Chapter02.md) gives `extension_error_book`. Lipschitz continuity followed by Jensen's inequality gives `projection_le_extension`. Together they yield

$$
|F(u)-f(u)|\le 2G\delta\quad (u\in K),\qquad f(\Pi_K x)\le F(x)\quad(x\in\mathbb R^d).
$$

For general $\kappa\ge 0$, `extension_error` integrates the radius exactly to give $0\le F(u)-f(u)\le (G+\kappa)d\delta/(d+1)$ on $K$.

**Why the penalty matters in the public PDF.** In `extension_counterexample`, take $K=\{0\}$, $f(x)=\lVert x\rVert$ and $G=\kappa=1$. The integrand at the origin is $2\lVert z\rVert$, so the error is $2d\delta/(d+1)>\delta$ for $d>1$. This violates the stated bound even at the prescribed penalty.

The same issue occurs in a decision set with interior. In `extension_ball_counterexample`, take $K$ to be a closed ball centered at the origin of radius $0<r<\delta(d-1)/(d+1)$. The distance penalty is at least $\lVert z\rVert-r$, so the error at the center is at least $2d\delta/(d+1)-r>\delta$.

The separate inequality $F(\Pi_K x)\le F(x)+\delta G$ in the public PDF also holds at $\kappa=G$. The proof in `projection_extension` uses the midpoint inequality for the distance penalty.

## Theorem 12.4 with a revised radius

For the projected predictions $x_t=\Pi_K x_t^N$, use the two parts of Lemma 12.3 in Lemma 12.5 with $L=2G$ and $\beta=2dG/\delta$. Projection adds no error and the comparator costs at most $2G\delta$ per round. Taking $\delta=D/(\gamma\sqrt N)$, `boost_book` gives

$$
\begin{aligned}
\sum_{t=1}^T\big(f_t(x_t)-f_t(h(a_t))\big)
&\le \frac{4dGD^2T}{\delta\gamma^2 N}+2GT\delta+\frac{2GD}{\gamma}R\\
&\le \frac{6dGDT}{\gamma\sqrt N}+\frac{2GD}{\gamma}R.
\end{aligned}
$$

The last step uses $4d+2\le 6d$. The radius $D/\sqrt{\gamma N}$ in the public PDF would leave a factor $\gamma^{-3/2}$ in the first term.

The sharper bound in `boost_regret` replaces $2GT\delta$ by $2GTd\delta/(d+1)$. With $\delta=2D/(\gamma\sqrt N)$, `boost_tuned` reduces the leading constant to 4. The applications below use this variant.

## Moreau smoothing

For Exercise 3, `moreau_smooth`, `moreau_lipschitz` and `moreau_error` prove that the Moreau envelope of a convex $G$-Lipschitz loss has a $1/\tau$-Lipschitz gradient, is $G$-Lipschitz, and satisfies $0\le f-M_\tau f\le \tau G^2/2$. Convexity matters here. For example, $f(x)=-|x|$ gives $M_\tau f(x)=-|x|-\tau/2$, which is not differentiable at zero.

For Exercise 4, `moreau_boost` only requires convexity and the Lipschitz property on compact $K$. It first extends $f$ by $q(x)=\min_{u\in K}(f(u)+G\lVert x-u\rVert)$. Projection gives $f(\Pi_K x)\le q(x)$, and $q=f$ on $K$. Taking $F=M_\tau q$ and $\tau=2D/(G\gamma\sqrt N)$ gives

$$
\sum_{t=1}^T\big(f_t(x_t)-f_t(h(a_t))\big)
\le \frac{2GDT}{\gamma\sqrt N}+\frac{GD}{\gamma}R.
$$

Both constructions assume access to the full loss after each prediction. The theorems use exact gradients and projections and make no running time claim.

## Applications

The following specializations for Exercises 1 and 2 illustrate the bounds. They are informal.

- **Binary classification.** Take $K=[-1,1]$, $c=0$ and loss $(1-y_t x)/2$ for labels $y_t\in\{-1,1\}$. The contextual weak learner accepts any linear coefficient of magnitude at most $1/2$. Predict $+1$ with probability $(1+x)/2$ to obtain this expected mistake loss. With $G=1/2$, $D=2$ and $d=1$, the ball bound gives expected excess mistakes at most $4T/(\gamma\sqrt N)+2R/\gamma$ for a fixed sequence.
- **Article placement.** Use the simplex on $m$ articles with uniform baseline and policies mapping contexts to distributions. A weak learner must satisfy Definition 12.1 for all cost vectors whose largest and smallest entries differ by at most one. For full click reward vectors $r_t\in[0,1]^m$, take loss $-r_t^\top x$, $D=\sqrt 2$, $G=\sqrt m$. Sampling articles from $x_t$ gives an expected click shortfall at most $4m\sqrt{2m}T/(\gamma\sqrt N)+2\sqrt{2m}R/\gamma$ against any fixed policy mixture. Observing only the selected article's click would require additional analysis.
