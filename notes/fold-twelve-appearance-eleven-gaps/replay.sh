#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
c++ -std=c++20 -O3 -Wall -Wextra -Wpedantic check_residues.cpp -o "$work/field"
for step in first second; do
    c++ -std=c++20 -O3 -Wall -Wextra -Wpedantic "check_$step.cpp" -lgmpxx -lgmp -o "$work/$step"
done
"$work/field" > "$work/residues"
"$work/first" "$work/residues" > "$work/first_core"
"$work/second" "$work/first_core"
