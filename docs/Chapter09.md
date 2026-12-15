# Learning theory and generalization

[Hazan, *Introduction to Online Convex Optimization*, Chapter 9, pp. 151–167](https://arxiv.org/pdf/1909.05207v3#page=173) · [Lean sources](../LeanOCO/Chapter09)

The supervised learning results use a [finite law](../LeanOCO/Chapter09/Law.lean) on labeled examples $z=(x,y)$. Example weights can be zero. Sampling is with replacement and the law of each tuple is the product of the coordinate masses. For a predictor $h$, write $L(h)=\mathbb E_z\ell(h,z)$. Finiteness of the data support places no bound on the number of hypotheses.

## No free lunch

[Theorem 9.1](../LeanOCO/Chapter09/NoFreeLunch.lean) holds for a deterministic learner of binary labels on any nonempty finite domain $X$. For each tuple of $m$ inputs, pair the target concept with the one that flips every label outside the sample. The learner sees identical examples. On each unseen point the two mistakes sum to one. Averaging over all targets and then choosing a maximizer gives a realizable concept $C$ such that

$$
\mathbb E_S L(A(S))\ge \frac12\left(1-\frac{m}{|X|}\right).
$$

For $|X|\ge 2m$, the probability of error at least $1/10$ is at least $1/6$. This improves the $1/10$ probability in the statement. Increasing the domain size also gives the expectation bound in Exercise 1.

## Finite classes and PAC learning

[Definitions 9.2–9.3 and Theorem 9.4](../LeanOCO/Chapter09/PAC.lean) use proper learning. For the realizable guarantee the distribution must admit a zero-risk predictor, as discussed immediately after Definition 9.2. The agnostic version compares with every member of the class. No zero-risk assumption is needed there.

For a finite nonempty $H$, losses in $[0,1]$, $\epsilon,\delta>0$ and positive $T$, empirical risk minimization succeeds with probability at least $1-\delta$ when

$$
T\ge \frac{8}{\epsilon^2}\log\frac{|H|}{\delta}.
$$

The proof fixes a true risk minimizer and controls each hypothesis's excess loss relative to it. A union bound over the class makes the guarantee simultaneous. There is no convexity requirement on $H$.

## Online to batch

[Algorithm 29 and Theorem 9.5](../LeanOCO/Chapter09/Generalization.lean) allow any convex class in a real vector space, with convex loss in $[0,1]$ for each example on that class. Predictions are functions of the data strictly before the current draw. For a fixed comparator $u$, suppose the total empirical excess over $u$ is at most $R$ on every sample. Write $\bar h$ for the arithmetic mean of the $T$ pre-update predictions. For $0<\delta\le1$,

$$
\Pr\left\{L(\bar h)>L(u)+\frac RT+\sqrt{\frac{8\log(1/\delta)}T}\right\}\le\delta.
$$

One martingale suffices. Half the difference between the population and observed excess loss has magnitude at most one. Replacing the current observation with an independent copy leaves the joint law unchanged and preserves all earlier predictions. This proves conditional centering. The one-sided bound and Jensen's inequality give the result. Using one excess-loss process replaces $\log(2/\delta)$ by $\log(1/\delta)$.

For a target error $\epsilon>0$, `online_confidence` gives the explicit sufficient conditions $R/T\le\epsilon/2$ and $T\ge32\log(1/\delta)/\epsilon^2$. The split leaves room for both sources of error.

## Martingales

[Definition 9.6 and Theorem 9.7](../LeanOCO/Chapter09/Azuma.lean) give each one-sided bound $e^{-c^2/(2T)}$ and the two-sided bound $2e^{-c^2/(2T)}$ for increments bounded by one and $c\ge0$. The finite proof tests centering against functions of the past. The exponential chord through the endpoints gives the conditional moment bound via $\cosh(a)\le e^{a^2/2}$.

[The general version of Theorem 9.7](../LeanOCO/Chapter09/MeasureAzuma.lean) works on any probability space, with a real martingale adapted to an arbitrary filtration indexed by the natural numbers. The increment bound only needs to hold almost surely. The proof uses conditional expectations to cancel the linear term in the exponential chord bound and proves integrability of the exponential factors along the way.

**Equation (9.2).** The two tail probabilities need not agree. For one step from zero, take $+1$ with probability $1/3$ and $-1/2$ with probability $2/3$. The increment is centered and bounded by one. At threshold $3/4$ the upper tail is $1/3$ and the lower tail is zero. Apply the same exponential argument to the negated martingale to get the second inequality.

## Compression

[Definition 9.8 and Theorem 9.9](../LeanOCO/Chapter09/Compression.lean) allow an ordered tuple of $k$ compression indices, with repetitions. For a fixed decoder and a sample of size $T>k$,

$$
\Pr\{\text{some consistent decoding has risk}>\epsilon\}
\le T^k e^{-\epsilon(T-k)}.
$$

This uniform statement permits choosing the indices after seeing the entire sample. For each fixed index tuple, condition on the data at the distinct selected positions. At least $T-k$ independent observations remain. Their agreement probability for a bad decoded hypothesis is at most $(1-\epsilon)^{T-k}$ when $0\le\epsilon\le1$. Sum over index tuples. The proof on p. 163 needs this held-out exponent because the decoder has already seen the compressed examples.

For $0<\delta\le1$ the bound gives risk at most $(k\log T+\log(1/\delta))/(T-k)$. The chapter's simpler $8k\log(T/\delta)/T$ conclusion also holds for $1\le k<T$. Whenever a consistent compression exists, the conclusion applies to every consistent choice.

## Exercises 1–3

[Exercises.lean](../LeanOCO/Chapter09/Exercises.lean) gives three applications.

1. For fixed $m$ and $\epsilon>0$, choose a finite domain with more than $m/(2\epsilon)$ points. Every learner then has a realizable target on which its expected risk is at least $1/2-\epsilon$.
2. With probability $\rho$ replace the binary label by a fresh fair coin. The original target has risk exactly $\rho/2$ under this noisy law. For a finite class containing the target, the same sample size as in Theorem 9.4 gives ERM risk at most $\rho/2+\epsilon$ with probability at least $1-\delta$.
3. Equation (9.3) follows because both the expected loss and the observed loss lie in $[0,1]$.
