# Learning in changing environments

[Hazan, *Introduction to Online Convex Optimization*, Chapter 10, pp. 169–182](https://arxiv.org/pdf/1909.05207v3#page=191) · [Lean sources](../LeanOCO/Chapter10)

## Dynamic regret

[Theorem 10.1](../LeanOCO/Chapter10/Dynamic.lean) reuses the Chapter 3 projected update. Let $D$ bound the diameter, $G$ bound the norms of the observed subgradients, and $P=1+\sum_{t=1}^{T-1}\lVert u_{t+1}-u_t\rVert$. Put $C=D^2+2D(P-1)$. For any feasible comparator sequence and constant step $\eta>0$,

$$
\sum_{t=1}^T(f_t(x_t)-f_t(u_t))
\le\frac{C}{2\eta}+\frac{\eta G^2 T}{2}.
$$

With positive $D,G,T$ and known $P$ and $T$, setting $\eta=\sqrt C/(G\sqrt T)$ gives $G\sqrt{TC}$. A constant comparator recovers $DG\sqrt T$. The proof compares consecutive squared distances to the two comparators at each switch. The reverse triangle inequality bounds the change by $2D\lVert u_{t+1}-u_t\rVert$. This works for every diameter, even below one, and does not assume the domain contains the origin. Lean uses the zero-based OGD time index for this result.

## Adaptive regret and Fixed Share

[Definition 10.2](../LeanOCO/Chapter10/Mixture.lean) uses one-based intervals $[r,s]$, including singletons. An upper bound against every decision in every interval also bounds the supremum of interval regret with an infimum over comparators. A restarted base learner has bound $B$ if its copy starting at $r$ achieves regret at most $B$ on every prefix $[r,s]$ through the horizon.

For an $\alpha$-exp-concave loss with $\alpha>0$, let $p_t$ be the mixture distribution, $x_t$ the weighted average of the active expert predictions, and $q_t$ the normalized exponential update using that round's losses. The book denotes $q_t$ by $\hat p_{t+1}$. Jensen's inequality gives

$$
\alpha(f_t(x_t)-f_t(x_t^i))\le\log q_t^i-\log p_t^i.
$$

[Algorithm 30 and Lemma 10.4](../LeanOCO/Chapter10/FixedShare.lean) set $p_{t+1}^i=(1-\delta)q_t^i+\delta/N$. In particular the floor $\delta/N$ in the proof of Theorem 10.3 applies to the **mixed** weights $p_t^i$. A raw posterior can be arbitrarily small. Telescoping the mixed weights gives the following cost against expert $i$ on an interval of length $m$, for $0<\delta\le1/2$,

$$
\sum_{t=r}^s(f_t(x_t)-f_t(x_t^i))
\le\frac{\log(N/\delta)+2\delta m}{\alpha}.
$$

With $\delta=1/(2T)$ this is at most $(\log(2NT)+1)/\alpha$. [Algorithm 32 and Theorem 10.6](../LeanOCO/Chapter10/FixedShare.lean) use $N=T$ restarts. On $[r,s]$ comparison with restart $r$ therefore costs at most $B+(\log(2T^2)+1)/\alpha$. A future expert can predict any feasible point until its start date. The printed zero prediction works when zero is feasible.

## Follow the Leading History

[Algorithms 31 and 33](../LeanOCO/Chapter10/History.lean) have the same weight recursion. Retain the posterior weights of surviving experts, add the new expert with mass $1/t$, and normalize. Without pruning this gives Algorithm 31 exactly. With pruning the total before normalization is at most $1+1/t$, so

$$
p_{t+1}^i\ge\frac{t}{t+1}q_t^i
\quad\text{for survivors},\qquad
p_{t+1}^{t+1}\ge\frac1{t+1}.
$$

### Correction to Proposition 10.8

For $t\ge2$ an expert continuing from $t-1$ incurs a **positive** log correction,

$$
\alpha(f_t(x_t)-f_t(x_t^i))
\le\log q_t^i-\log q_{t-1}^i+\log\frac{t}{t-1}.
$$

[HistoryCheck.lean](../LeanOCO/Chapter10/HistoryCheck.lean) checks the correction and a counterexample to the printed reciprocal. Set $\alpha=1$ and all losses to zero. At time two the first expert is still active. Its previous posterior was one, its current posterior is at most one, and the printed right side is strictly negative. The loss gap is zero.

### Interval and resource bounds

[Theorem 10.5 and Lemma 10.9](../LeanOCO/Chapter10/History.lean) use the potential $\log p_t^i+\log t$ through the penultimate round. On the final round $q_s^i\le1$ suffices, even if the expert is about to be pruned. If expert $r$ survives to $s$, regret on $[r,s]$ is at most $B+\log(s)/\alpha$. This holds on every interval for unpruned FLH.

[Dyadic pruning](../LeanOCO/Chapter10/Pruning.lean) keeps a positive start date $i$ at time $t$ precisely when $i\le t$ and $t-i\le4\cdot2^k+1$ for some $k$ with $2^k\mid i$. The largest such power gives the book's lifetime. Each level inspects at most six recent multiples. The only possible new start at the next round is $t+1$, which always enters.

Every interval ending at $s$ contains a surviving start in its first half. Remove the suffix beginning at that start. The remaining prefix has length at most half the original length. Iterating this argument proves [Lemma 10.10 and Theorem 10.7](../LeanOCO/Chapter10/History.lean). For $m=s-r+1$ and $B\ge0$,

$$
R_{[r,s]}\le(1+\lfloor\log_2 m\rfloor)\left(B+\frac{\log s}{\alpha}\right),
\qquad
|S_t|\le6(1+\lfloor\log_2 t\rfloor).
$$

The [per-round work bound](../LeanOCO/Chapter10/Pruning.lean) charges at most $V$ for each active learner's update and its weight arithmetic. Their total cost in any single round $t\le T$ is at most $6(1+\lfloor\log_2 T\rfloor)V$. This cost model excludes the implementation details of set maintenance. The proofs take the restarted predictions and their prefix guarantees as inputs, so the base learner is interchangeable.
