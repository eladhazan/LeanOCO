# Games, duality and regret

[Hazan, *Introduction to Online Convex Optimization*, Chapter 8, pp. 139–147](https://arxiv.org/pdf/1909.05207v3#page=161) · [Lean sources](../LeanOCO/Chapter08)

Two proofs establish the results independently. The game proof uses the actual plays of exponentiated gradient. For general linear programs, a finite elimination proof also deals with empty feasible sets.

## Linear programming duality

[Theorem 8.1](../LeanOCO/Chapter08/Duality.lean) treats the primal and dual problems

$$
\min_{x\ge0,\ Ax\ge b} c^\top x,\qquad
\max_{y\ge0,\ A^\top y\le c} b^\top y.
$$

| Primal feasible | Dual feasible | Conclusion |
| --- | --- | --- |
| Yes | Yes | Both optima are attained and equal. |
| Yes | No | The primal objective is unbounded below. |
| No | Yes | The dual objective is unbounded above. |
| No | No | Neither program has a feasible point. This occurs with $A=0$, $b=1$ and $c=-1$ in one dimension. |

The phrase “equal or unbounded” on p. 141 needs the qualification that at least one side is feasible.

[Farkas.lean](../LeanOCO/Chapter08/Farkas.lean) eliminates one nonnegative variable at a time. Rows with positive coefficient give lower bounds. Pairing each with every upper bound and retaining the rows with nonpositive coefficient gives a reduced system. Nonnegative combinations of these rows are still nonnegative combinations of the original rows. This proves that infeasibility supplies a certificate $y\ge0$, $A^\top y\le0$, $b^\top y>0$.

For strong duality, apply the alternative to the joint system of primal feasibility, dual feasibility and $b^\top y-c^\top x\ge0$. A certificate for this system would give nonnegative vectors $u,v$ and a scalar $s\ge0$ with

$$
A^\top u\le sc,\qquad Av\ge sb,\qquad b^\top u>c^\top v.
$$

At positive $s$ this contradicts weak duality after scaling. At $s=0$ the two original feasible witnesses imply $b^\top u\le0\le c^\top v$. Thus the joint system has a solution. Weak duality gives equality and proves optimality.

## Zero-sum games

In [Definition 8.2](../LeanOCO/Chapter08/Game.lean), $A_{ij}$ is the row player's loss and the column player's reward. The row player minimizes. The column player maximizes. For mixed strategies $p,q$, the payoff is $p^\top A q$. The proofs allow any two finite nonempty action types. The primal constraints $p^\top A e_j\le v$ for every $j$ are equivalent to the corresponding inequality against every mixed column. The dual characterization is symmetric.

## Algorithm 28 and Lemma 8.4

[Game.lean](../LeanOCO/Chapter08/Game.lean) starts at the uniform row distribution $p_1$. Each round chooses a pure column $j_t$ maximizing $p_t^\top A e_j$, then updates

$$
p_{t+1}(i)=\frac{p_t(i)\exp(-\eta A_{i j_t})}
{\sum_k p_t(k)\exp(-\eta A_{k j_t})}.
$$

In the maximization step, $j_t$ selects an action attaining the maximum. Ties use a fixed choice rule. The denominator on line 5 must use $p_t(k)$ under the sum over $k$ so that the next distribution sums to one.

For $\lvert A_{ij}\rvert\le1$, [Hoeffding.lean](../LeanOCO/Chapter08/Hoeffding.lean) proves the sharper constant needed in (8.1). The second derivative of the logarithm of the exponential normalizer is the variance under the tilted distribution, at most one. Two derivative comparisons and a telescoping argument give regret at most $\log(n)/\eta+T\eta/2$ against any pure row when $\eta>0$.

Set $\eta=\sqrt{2\log(n)/T}$ with $T>0$. The theorem `response_regret_mixed` proves (8.1) against any fixed mixed row strategy by averaging the pure-row bounds. The returned average $\bar p$ and the empirical distribution $\bar q$ of responses are feasible. They satisfy

$$
\max_j \bar p^\top A e_j-\min_i e_i^\top A\bar q
\le \sqrt{\frac{2\log n}{T}}.
$$

This also covers the single-row case, when the gap vanishes. The theorem `simpleLP_approx` proves that $T\ge 2\log(n)/\varepsilon^2$ suffices for accuracy $\varepsilon>0$ against every mixed column. The approximation guarantee uses the normalization of Definition 8.2. For a table bounded by $B>0$, apply the algorithm to $A/B$ and multiply the gap by $B$.

## Theorem 8.3

[Minimax.lean](../LeanOCO/Chapter08/Minimax.lean) first obtains a row minimizer and a column maximizer independently by compactness. If their security levels had a positive gap, a sufficiently long run of Algorithm 28 would produce a strictly smaller gap, contradicting optimality. Scaling gives the result for every real matrix of finite size with nonempty action sets. The proof gives a value $v$ and a saddle pair $p,q$ satisfying

$$
p^\top A q'\le v=p^\top A q\le {p'}^\top A q
$$

for all mixed deviations $p',q'$. The theorem `minimax_eq` gives the nested optimization identity on p. 143,

$$
\inf_p \sup_q p^\top A q = \sup_q \inf_p p^\top A q.
$$

The theorem `value_eq` gives equality of the infimum and supremum for the two game LPs on p. 144.
