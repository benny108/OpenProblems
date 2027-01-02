#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake update
lake exe cache get Mathlib.Analysis.InnerProductSpace.Basic Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.GCongr Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination
for file in Routing.lean Circle.lean; do
  lake env lean -DwarningAsError=true "$file"
done
