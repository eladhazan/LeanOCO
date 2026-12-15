# Boosting and regret

[Hazan, *Introduction to Online Convex Optimization*, Chapter 11, pp. 185–192](https://arxiv.org/pdf/1909.05207v3#page=207) · [Lean sources](../LeanOCO/Chapter11)

## Definition 11.1 and the sampling model

[Reduction.lean](../LeanOCO/Chapter11/Reduction.lean) treats binary classification with a realizable target $y$. For an ordered sample of $m$ inputs, a policy assigns a probability vector to the training indices. A weak call draws $k$ labeled examples independently with replacement from this vector and returns a classifier. The weak algorithm is deterministic given those $k$ examples. Its failure probability is at most $\beta$ under every reweighting, where failure means weighted error **strictly greater** than $1/2-\gamma$. This allows equality in the weak guarantee, as in Definition 11.1. The stricter failure event in §11.2.1 is unnecessary.

[Strong.lean](../LeanOCO/Chapter11/Strong.lean) formalizes the distributional hypothesis `WeakPAC` on a finite input domain. The lemma `push_iid_prob` proves that drawing indices and reading off the corresponding inputs gives the same joint law as independent sampling from their induced distribution. Thus `WeakPAC.reweight` supplies exactly the weak guarantee used on the sampling tree, including for repeated inputs.

The probability of a transcript is evaluated by nested finite sums. The policy's state changes after observing each classifier, so the calls need not be mutually independent. Conditional on the current state the failure bound applies to the next call. Induction bounds the probability that any call fails by $T\beta$.

## Algorithm 34 and Theorem 11.2

The OCO player minimizes the indicator of **correctness** $r_t(i)=\mathbf 1\{h_t(x_i)=y(x_i)\}$, as in the pseudocode. This directs weight toward the examples still being misclassified. With successful calls and regret at most $B$ against each example, each signed vote margin satisfies

$$
y(x_i)\sum_{t=1}^T h_t(x_i)
=2\sum_{t=1}^T r_t(i)-T
\ge 2(T\gamma-B).
$$

Labels in this display are encoded as $\pm1$. Thus $B<T\gamma$ suffices for perfect training accuracy. The book's $B\le T\gamma/2$ and $\beta=\delta/(2T)$ give failure probability at most $\delta/2$, leaving the other half of the budget for generalization. The proof compares with each example directly and avoids choosing a distribution on a possibly empty set of mistakes.

[EG.lean](../LeanOCO/Chapter11/EG.lean) instantiates the policy with the normalized exponential update from Chapter 5. Updating the signed cost $2r_t-1$ at rate $\eta$ equals updating $r_t$ at rate $2\eta$. The [log-weight inequality from Chapter 8](../LeanOCO/Chapter08/Hoeffding.lean) gives

$$
B\le \frac{\log m}{2\eta}+\frac{T\eta}{4}.
$$

With $\eta=2\gamma$, the strict condition $2\gamma^2T>\log m$ suffices. This uses the positive-margin criterion above.

## Algorithm 35

[AdaBoost.lean](../LeanOCO/Chapter11/AdaBoost.lean) analyzes the data-dependent coefficient $\alpha_t=\tfrac12\log((1-\varepsilon_t)/\varepsilon_t)$. A perfect round can return its classifier immediately. This handles the singular formula at $\varepsilon_t=0$, since the weights have full support. The finite sampling tree may continue with unused calls after such a round. Any perfect classifier in that transcript is valid on the sample.

When no round is perfect, the weight normalizer satisfies $Z_t^2=4\varepsilon_t(1-\varepsilon_t)\le e^{-4\gamma^2}$ on successful calls. Iterating yields

$$
\frac1m\sum_{i=1}^m
\exp\left(-y(x_i)\sum_{t=1}^T \alpha_t h_t(x_i)\right)
\le e^{-2\gamma^2T}.
$$

An erroneous or tied vote contributes at least $1/m$ to the left side. Consequently $2\gamma^2T>\log m$ and $\beta=\delta/T$ give zero training error with probability at least $1-\delta$. The coefficient rule itself uses no input $\gamma$.

## Generalization of the unweighted vote

[Generalization.lean](../LeanOCO/Chapter11/Generalization.lean) encodes Algorithm 34's $T$ calls by $Tk$ indices in sampling order, allowing repetitions. The decoder recovers the classifiers by applying the fixed weak algorithm to the labeled blocks. These blocks determine the unweighted majority. AdaBoost's adaptive voting coefficients are outside this decoding argument.

[Chapter 9's compression estimate](../LeanOCO/Chapter09/Compression.lean) applies simultaneously to all consistent transcripts. For $Tk<m$, the following sufficient condition gives population error at most $\epsilon$ with probability at least $1-\delta$ over the training sample and all weak calls, assuming $2\gamma^2T>\log m$ and $\beta=\delta/(2T)$.

$$
Tk\log m+\log(2/\delta)\le\epsilon(m-Tk).
$$

The theorem `weak_pac_to_strong` proves the weak-to-strong implication on finite domains using just one confidence level of the weak learner. There is a subtle dependence in the sample-size argument above. Increasing $m$ changes $T$ and thus the required confidence of the weak calls, which can change $k$.

For an existence proof, take $k$ at confidence $1/2$. Every reweighting admits at least one successful ordered block, so a consistent majority exists. Select a consistent vote from the finite list of all candidate transcripts. For example, take $m=N^4$, $T=N^2$ for an integer satisfying

$$
N>\max\left\{1,\frac{2}{\gamma^2}, k+\frac{4k+\log(1/\delta)}{\epsilon}\right\}.
$$

This proves improper PAC learnability without assumptions on how $k$ grows as the failure probability tends to zero. The exhaustive selection argument makes no claim of computational efficiency.
