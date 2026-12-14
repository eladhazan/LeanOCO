# LeanOCO

A Lean 4 companion to Elad Hazan’s [*Introduction to Online Convex Optimization*](https://arxiv.org/abs/1909.05207v3).

We start with Chapter 7, §7.5. Online conditional gradient takes one Frank–Wolfe step per round on a regularized sum of past linear losses. The key question is how well that single step tracks a minimizer as the objective changes.

## Proof components

- [Quadratic progress and drift](LeanOCO/Chapter07/Progress.lean) for the objective of Algorithm 27
- [Step sizes](LeanOCO/Chapter07/Schedule.lean) and [tracking induction](LeanOCO/Chapter07/Tracking.lean) for Lemma 7.4
- [Approximate regularized leaders](LeanOCO/Chapter07/Leaders.lean) and [cumulative error](LeanOCO/Chapter07/Sums.lean) for Theorem 7.3

The current modules prove the component bounds. The end-to-end algorithm theorem is in progress. Rounds are indexed from zero.

## Reproduce

Install [Lean via elan](https://lean-lang.org/install/) and run these commands from the repository root.

```sh
lake exe cache get $(awk '/^public import Mathlib/ {print $3}' LeanOCO/Basic.lean)
lake build
lake env lean Audit.lean
```

Lean and Mathlib are pinned. The audit checks the transitive axiom dependencies of each public theorem in the project namespace.
