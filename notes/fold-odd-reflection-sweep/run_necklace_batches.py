"""Run and resume a necklace sweep, with one atomic output per prefix."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from subprocess import PIPE, Popen, run
from tempfile import TemporaryFile


def completed_output(output, length):
    lines = output.rstrip().splitlines()
    if not lines:
        return False
    last = lines[-1].split()
    return (
        len(last) == 7
        and last[:4] == ["necklace", "length", str(length), "tested"]
        and last[4].isdigit()
        and last[5] == "survived"
        and last[6].isdigit()
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sweep", type=Path)
    parser.add_argument("length", type=int)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--parameter", type=int, default=37)
    parser.add_argument("--prime", type=int, choices=(998244353, 2147483647), default=998244353)
    parser.add_argument("--indexed", action="store_true", help="join suffixes by both centered moments")
    parser.add_argument("--moments", action="store_true", help="screen the centered height moments")
    parser.add_argument("--shared-index", action="store_true", help="share the index across workers")
    parser.add_argument("--left-height", type=int, nargs=2, metavar=("LOW", "HIGH"),
                        help="restrict the height at the indexed suffix cutoff")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--prefix-depth", type=int, default=10)
    parser.add_argument("--limit", type=int, help="maximum number of unfinished prefixes to run")
    args = parser.parse_args()
    if not 0 < args.parameter < args.prime:
        parser.error("require a nonzero parameter in the selected field")
    if args.length < 3 or args.length % 2 == 0:
        parser.error("require an odd length of at least three")
    if not 0 <= args.prefix_depth < args.length or args.jobs < 1:
        parser.error("require a prefix depth smaller than the length and at least one job")
    if args.indexed and (not args.moments or args.length < 31 or args.prefix_depth > args.length - 16):
        parser.error("--indexed requires moments, length at least 31, and a prefix depth at most length minus 16")
    if args.shared_index and not args.indexed:
        parser.error("--shared-index requires --indexed")
    if args.left_height is not None and (not args.indexed or args.left_height[0] > args.left_height[1]):
        parser.error("--left-height requires an ordered interval and --indexed")
    if args.limit is not None and args.limit < 1:
        parser.error("require a positive prefix limit")

    sweep = args.sweep.resolve()
    args.directory.mkdir(parents=True, exist_ok=True)
    manifest = args.directory / "sweep.json"
    parameters = {
        "length": args.length,
        "prefix_depth": args.prefix_depth,
        "parameter": args.parameter,
        "executable_sha256": sha256(sweep.read_bytes()).hexdigest(),
    }
    field_args = []
    if args.left_height is not None:
        parameters["left_height"] = args.left_height
        field_args.extend(["--left-height", *map(str, args.left_height)])
    if args.prime == 2147483647:
        parameters["prime"] = args.prime
        field_args.append("--prime31")
    if args.moments:
        parameters["moments"] = True
        field_args.append("--moments")
    if args.indexed:
        parameters["indexed"] = True
        field_args.append("--indexed")
    if args.shared_index:
        parameters["shared_index"] = True
    if manifest.exists():
        if json.loads(manifest.read_text()) != parameters:
            raise SystemExit("Use the original sweep executable and arguments to resume this directory.")
    else:
        if any(args.directory.iterdir()):
            raise SystemExit("Use an empty directory for a new sweep.")
        manifest.write_text(json.dumps(parameters, sort_keys=True, indent=2) + "\n")

    prefixes = ["".join(bits) for bits in product("01", repeat=args.prefix_depth)]

    def log(prefix):
        return args.directory / f"necklace-{prefix}.txt"

    missing = []
    for prefix in prefixes:
        path = log(prefix)
        if not path.is_file() or not completed_output(path.read_text(), args.length):
            missing.append(prefix)

    batch = missing[:args.limit]
    print(f"Length {args.length}, {len(prefixes) - len(missing)}/{len(prefixes)} prefixes complete. "
          f"Running {len(batch)}.", flush=True)

    def save(prefix, output):
        if not completed_output(output, args.length):
            raise ValueError(f"Invalid output for prefix {prefix}")
        path = log(prefix)
        temporary = path.with_suffix(".tmp")
        temporary.write_text(output)
        temporary.replace(path)

    if args.shared_index and batch:
        pending = set(batch)
        with TemporaryFile(mode="w+t") as shard_list:
            shard_list.writelines(prefix + "\n" for prefix in batch)
            shard_list.seek(0)
            command = [sweep, str(args.parameter), str(args.length), "--indexed-batch",
                       str(args.jobs), *field_args]
            with Popen(command, stdin=shard_list, stdout=PIPE, text=True) as process:
                prefix = None
                records = []
                for line in process.stdout:
                    if line.startswith("shard ") and prefix is None:
                        prefix = line.removeprefix("shard ").removesuffix("\n")
                        if prefix not in pending:
                            raise ValueError(f"Unexpected shard {prefix}")
                        continue
                    if prefix is None:
                        raise ValueError("Output before shard header")
                    records.append(line)
                    if line.startswith("necklace "):
                        save(prefix, "".join(records))
                        pending.remove(prefix)
                        prefix = None
                        records.clear()
                        completed = len(batch) - len(pending)
                        if completed % 32 == 0 or not pending:
                            print(f"Length {args.length}, {completed}/{len(batch)} new prefixes complete.",
                                  flush=True)
                if process.wait() != 0 or pending:
                    raise RuntimeError("Shared sweep exited before all prefixes completed")
        return

    def execute(prefix):
        result = run([sweep, str(args.parameter), str(args.length), "--necklaces", prefix, *field_args],
                     capture_output=True, text=True, check=True)
        save(prefix, result.stdout)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for completed, _ in enumerate(pool.map(execute, batch), 1):
            if completed % 32 == 0 or completed == len(batch):
                print(f"Length {args.length}, {completed}/{len(batch)} new prefixes complete.", flush=True)


if __name__ == "__main__":
    main()
