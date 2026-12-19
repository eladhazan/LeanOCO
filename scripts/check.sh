#!/usr/bin/env bash
# Run from any directory. The pinned manifest selects the upstream modules.
set -euo pipefail
cd "$(dirname "$0")/.."

# Fetch the transitive Mathlib cache for the book and for the imported
# Lemmata modules. Lake builds Lemmata itself from source.
lake env true
roots=()
while IFS= read -r mod; do
  roots+=("$mod")
done < <(awk '/^(public )?import Mathlib[.]/ {print $NF}' LeanOCO/*.lean LeanOCO/Chapter*/*.lean \
  .lake/packages/LeanOptimization/LeanOptimization/*/*.lean | sort -u)
lake exe cache get "${roots[@]}" \
  Mathlib.Analysis.Calculus.Deriv.Comp \
  Mathlib.Analysis.Calculus.Deriv.MeanValue \
  Mathlib.Analysis.Calculus.Deriv.Pow \
  Mathlib.Analysis.Calculus.FDeriv.Add \
  Mathlib.Analysis.Calculus.FDeriv.Basic \
  Mathlib.Analysis.Calculus.Gradient.Basic \
  Mathlib.Analysis.Convex.Deriv \
  Mathlib.Analysis.Convex.Function \
  Mathlib.Analysis.Convex.Slope \
  Mathlib.Analysis.InnerProductSpace.Basic \
  Mathlib.Analysis.InnerProductSpace.Calculus \
  Mathlib.Analysis.SpecialFunctions.Pow.Real \
  Mathlib.Order.ConditionallyCompleteLattice.Basic \
  Mathlib.Topology.EMetricSpace.Lipschitz \
  Mathlib.Topology.MetricSpace.HausdorffDistance
lake build
lake env lean Audit.lean

# Replay the compiled declarations in each LeanOCO module against its imports.
# Limit concurrent imports so the check also works on smaller machines.
LEAN_NUM_THREADS=2 lake env leanchecker -v LeanOCO
