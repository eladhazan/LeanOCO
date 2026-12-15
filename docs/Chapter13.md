# Blackwell approachability and online convex optimization

[Hazan, *Introduction to Online Convex Optimization*, Chapter 13, pp. 207–218](https://arxiv.org/pdf/1909.05207v3#page=229) · [Lean sources](../LeanOCO/Chapter13)

## The characterization and its hypotheses

[VectorGame.lean](../LeanOCO/Chapter13/VectorGame.lean) treats Definition 13.1. Given a finite payoff table, the two players choose probability vectors. Their independent mixed payoff is a continuous function, affine in each argument. The simplex for each player comes from the projected bandit algorithm of Chapter 6.

[Approach.lean](../LeanOCO/Chapter13/Approach.lean) formalizes Definitions 13.2–13.3 and Theorem 13.4. The action sets $X,Y$ and target $S$ are nonempty, compact and convex. Assume the vector payoff $U$ is continuous and separately affine on $X\times Y$. A strategy is causal if its round-$t$ action depends only on the first $t-1$ opponent actions. Then $S$ is approachable if and only if

$$
\forall y\in Y,\quad\exists x\in X,\quad U(x,y)\in S.
$$

For necessity, repeat one column forever. Every finite average belongs to the compact convex image $U(X,y)$, so the distance to $S$ can tend to zero only if this image meets $S$.

**Why the payoff hypothesis matters.** Definition 13.2 as printed allows an arbitrary payoff map. Take $X=Y=[0,1]$, $S=\{0\}$, and $U(x,y)=(x-y)^2$. Choosing $x=y$ satisfies the response condition. For any given causal policy, recursively choose the endpoint farther from its next play. Every round gives payoff at least $1/4$. Thus even continuity alone does not ensure the sufficiency direction or Lemma 13.6. The proof in [Counterexample.squared_error](../LeanOCO/Chapter13/VectorGame.lean) constructs the entire opposing sequence.

## The forward reduction

[Support.lean](../LeanOCO/Chapter13/Support.lean) proves Lemma 13.5 from the projection inequality in Chapter 2. If $p$ is the closest point of $S$ to $z$, the unit vector along $z-p$ maximizes $\langle w,z\rangle-h_S(w)$ over the unit ball. At $z=p$, choose zero.

For **Lemma 13.6**, fix $w$ in the unit ball and use Sion's theorem on the scalar game $\langle w,U(x,y)\rangle$. An optimal row $O(w)$ then satisfies

$$
\forall y\in Y,\qquad \langle w,U(O(w),y)\rangle\le h_S(w).
$$

The row can depend on $w$. Requiring a single row to hit the target for every column would be too strong. In a binary game with $U(x,y)=x_0-y_0$ and $S=\{0\}$, the response condition holds while every fixed mixed row misses by at least $1/2$ against some pure column.

In **Algorithm 37**, choose $w_t$ from past losses, play $O(w_t)$, observe $y_t$, and then form the current loss $h_S(w)-\langle w,U_t\rangle$ using $U_t=U(O(w_t),y_t)$. This order resolves the lag in the pseudocode. Theorem 13.7 gives

$$
\operatorname{dist}(\bar U_T,S)\le \frac{R_T}{T}.
$$

The theorem `oco_to_approach` constructs a causal strategy from a separating oracle and any causal OCO policy that stays in the unit ball and meets its regret guarantee on feasible reward streams. The theorem `ogd_strategy` uses Chapter 3 projected gradient descent. If $G>0$ bounds $\lVert s-U(x,y)\rVert$ over all feasible triples, a maximizing support point $s_t$ gives the subgradient $s_t-U_t$. One causal strategy for all horizons attains $3G/\sqrt T$. Compactness and continuity provide such a $G$. This proves sufficiency, and also the converse of Lemma 13.6 via necessity.

## The reverse reduction

[Polar.lean](../LeanOCO/Chapter13/Polar.lean) formalizes Lemma 13.8, Algorithm 38, Theorem 13.9 and the best response argument of §13.3.3. For any basepoint $b$, use the Euclidean product and define

$$
a_b(u)=(1,u-b),\qquad
Q_b=\{z:\langle z,a_b(u)\rangle\le0\text{ for all }u\in K\},\qquad
U_b(x,g)=(\langle g,x-b\rangle,-g).
$$

Then $\langle U_b(x,g),a_b(u)\rangle=\langle g,x-u\rangle$. Linear minimizers give responses in $Q_b$. The theorem for differentiable losses uses first-order optimality and the supporting inequality. For the approachability argument in finite dimensions, the opponent's action is the linear cost vector. A compact convex gradient set and a compact convex decision set give a continuous, separately affine game.

The polar is closed and convex but can be unbounded. Intersecting it with a closed ball containing all rewards preserves the response condition. The compact-target theorem applies to this intersection, which suffices for approachability of the full polar.

If the distance of the average reward to $Q_b$ is at most $\varepsilon$, the comparator-specific factor is $\sqrt{1+\lVert u-b\rVert^2}$. Taking $b\in K$ ensures $\lVert u-b\rVert\le D$ for diameter $D$. It follows that

$$
R_T(u)\le T(D+1)\varepsilon.
$$

The result uses comparators $a_b(u)$ from the augmented decision set, correcting the printed quantifier over the polar in the proof of Theorem 13.9.

For general convex losses, `feedback` recursively evaluates a supporting gradient at each play and feeds it to the linear game. The gradient must lie in the game's cost set at every feasible play. The proof of `feedback_causal` ensures the next action requires only past losses. This avoids applying minimax directly to a payoff that can be nonlinear in the decision. Both `approach_to_oco` and its linear specialization `approach_to_olo` give a vanishing bound on average regret, uniform in the comparator along each sequence. The files do not analyze running time.

**Why recentering matters.** The printed lift takes $b=0$. On $K=[2,3]$ with $x=3$ and $g=1$, the reward is $(3,-1)$ and the comparator $u=2$ gives regret one. The point $(14/5,-7/5)$ is in the polar and within $9/20$ of the reward. The diameter-only factor gives at most $2(9/20)=9/10$. For the uncentered lift use a radius bound, or assume $0\in K$.

## Exercises

| Exercise | Lean result |
|---|---|
| 13.1 | `approachable_no_common_row` gives the binary game above. |
| 13.2 | `polarSet_convex` proves convexity for the polar of any set. |
| 13.3 | `IsGame.necessary` gives a response to each column. |
| 13.4 | `blackwell` combines minimax, projected descent and necessity. |

The additional bipolar identity from §13.3.1 is proved in `bipolar` for nonempty closed convex cones, using the residual of the nearest-point projection as a separating vector.
