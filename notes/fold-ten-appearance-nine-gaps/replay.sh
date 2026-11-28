#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
replay_dir=$(mktemp -d)
trap 'rm -rf "$replay_dir"' EXIT
for test in check_residues check_jet; do
    c++ -std=c++20 -O3 -Wall -Wextra -Wpedantic "$test.cpp" -o "$replay_dir/$test"
    "$replay_dir/$test" "$@"
done
