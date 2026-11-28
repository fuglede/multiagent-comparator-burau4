#!/usr/bin/env bash
set -euo pipefail

source_dir=$(cd "$(dirname "$0")" && pwd)
shards=${2:-4}
mkdir -p "$1"
cd "$1"
printf 'Five-edge replay in %s\n' "$PWD"

c++ -Wall -Wextra -O3 -std=c++17 "$source_dir/root_sieve.cpp" -o sieve6
c++ -Wall -Wextra -O3 -std=c++17 -DSIEVE_ORDER=10 "$source_dir/root_sieve.cpp" -o sieve10
python3 -B "$source_dir/double_pivot.py" --shapes > shapes.txt
./sieve6 < shapes.txt > residues6.txt 2> sieve6.log
./sieve10 < shapes.txt > residues5.txt 2> sieve10.log
cat sieve6.log sieve10.log
python3 -B "$source_dir/double_pivot.py" --calibrate --validate residues6.txt
python3 -B "$source_dir/check_fifth.py" residues5.txt
python3 -B "$source_dir/check_exact.py" residues5.txt

pids=()
for ((shard=0; shard < shards; shard++)); do
  (
    time python3 -B "$source_dir/double_pivot.py" --solve residues6.txt --factor --fifth residues5.txt \
      --filter-children --jet-certificates --shards "$shards" --shard "$shard"
  ) > "shard-$shard.log" 2>&1 &
  pids+=("$!")
done

failed=0
for ((shard=0; shard < shards; shard++)); do
  status=0
  wait "${pids[shard]}" || status=$?
  printf '%s %s\n' "$shard" "$status"
  if ((status != 0)); then failed=1; fi
done > exit-codes.txt
if ((failed)); then
  cat exit-codes.txt
  exit 1
fi
python3 -B "$source_dir/summarize_sweep.py" residues6.txt . "$shards"
