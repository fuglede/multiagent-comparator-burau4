#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++20 ../fold-twelve-gamma-six/six-rank-certificates.cpp -o "$work/certificates"
g++ -O3 -std=c++20 primitive-gap-scan.cpp -o "$work/scan"
"$work/certificates" --emit-determinants > "$work/determinants"
"$work/scan" 200 200 < "$work/determinants" > "$work/candidates" 2> "$work/counts"
python3 check-candidates.py "$work/candidates" "$work/counts"
