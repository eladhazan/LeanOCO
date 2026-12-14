#!/usr/bin/env bash
# Run from any directory. The pinned manifest selects the upstream modules.
set -euo pipefail
cd "$(dirname "$0")/.."

# Fetch just the transitive Mathlib dependencies of the book and its two
# imported Lemmata modules. Lake builds Lemmata itself from source.
mapfile -t roots < <(awk '/^public import Mathlib/ {print $3}' LeanOCO/Basic.lean)
lake exe cache get "${roots[@]}" \
  Mathlib.Analysis.Calculus.FDeriv.Basic \
  Mathlib.Analysis.Calculus.Gradient.Basic \
  Mathlib.Analysis.Convex.Function \
  Mathlib.Analysis.InnerProductSpace.Calculus \
  Mathlib.Analysis.SpecialFunctions.Pow.Real \
  Mathlib.Order.ConditionallyCompleteLattice.Basic \
  Mathlib.Topology.EMetricSpace.Lipschitz \
  Mathlib.Topology.MetricSpace.HausdorffDistance
lake build
lake env lean Audit.lean
