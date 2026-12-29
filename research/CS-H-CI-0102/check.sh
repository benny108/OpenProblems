#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/*.olean "$tmp"/*.olean.* "$tmp"/*.ir; rmdir "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for source in Full Robust Folded Weights Triple Relaxed ThreeRisk RawAudit Split Quadratic Small Detector Update Sharp Boundary Calibration Geometry FoldLR ROC Width CountInfo Identity Stopped Mixed Symmetry Endpoint OneSided Threshold
do
  lean -o "$tmp/$source.olean" "$source.lean"
done
