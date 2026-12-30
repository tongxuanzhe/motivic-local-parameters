"""Validate the archived dependency ledger and, optionally, the Lean tree on disk."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re


def digest(b):
    return sha256(b).hexdigest()


def require(ok, what):
    if not ok:
        raise ValueError(what)


def verify(folder, source_root=None, compiled=False, entry=None):
    folder = Path(folder)
    if compiled and source_root is None:
        raise ValueError("--compiled requires --source-root")
    plan = json.loads((folder / "plan.json").read_bytes())
    checks = [json.loads(s) for s in (folder / "checks.jsonl").read_bytes().splitlines()]
    graph = plan["graph"]
    require(len(checks) == len(graph) == len(plan["rows"]), "record count")
    import_hashes = {}
    lines = reused = 0
    for j, ((name, deps), row) in enumerate(zip(graph.items(), checks), 1):
        require(re.fullmatch(r"OAI(?:\.[A-Za-z_0-9]+)+", name), name)
        require((row["j"], row["rc"], row["module"]) == (j, 0, name), name)
        meta = plan["rows"][name]
        require(meta["sha256"] == row["source"], name)
        require(re.fullmatch("[0-9a-f]{64}", row["olean"]), name)
        parents = [import_hashes[p] for p in deps if p.startswith("OAI.")]
        require(digest(" ".join(parents).encode("ascii")) == row["inputs"], name)
        require(all(p.startswith("OAI.") or p in plan["leaves"] for p in deps), name)
        if source_root is not None:
            path = Path(source_root).joinpath(*name.split("."))
            data = path.with_suffix(".lean").read_bytes()
            require(digest(data) == row["source"], name)
            require(len(data) == meta["bytes"], name)
            require(len(data.splitlines()) == meta["lines"], name)
            if compiled:
                require(digest(path.with_suffix(".olean").read_bytes()) == row["olean"], name)
                for leaf, expected in row.get("copy_digests", {}).items():
                    require(re.fullmatch(re.escape(path.name) + r"\.(olean|ir)(\.[a-z]+)?", leaf), leaf)
                    require(digest(path.with_name(leaf).read_bytes()) == expected, name + " " + leaf)
        lines += meta["lines"]
        import_hashes[name] = row["olean"]
        reused += int("reused" in row)
    if entry is None:
        root = next(reversed(graph))
        pending = [root]
    else:
        # Local assemblies import several independent branches of the same DAG.
        # Keep the roots external to the plan. Traversing from every node in
        # the plan itself would make the reachability check vacuous.
        entry = Path(entry)
        root = entry.name
        source = entry.read_bytes()
        imports = [s.strip() for s in source.decode("utf-8-sig").splitlines()
                   if re.match(r"^\s*import\s", s)]
        require(bool(imports), "no module imports in " + root)
        pending = []
        for line in imports:
            match = re.fullmatch(r"import\s+(OAI(?:\.[A-Za-z_0-9]+)+)", line)
            require(match is not None, "unsupported import: " + line)
            name = match.group(1)
            require(name in graph, "missing module: " + name)
            pending.append(name)
        require(len(set(pending)) == len(pending), "duplicate imports")
        print(f"{digest(source)} {root} | {len(pending)} direct imports")
    reachable = set()
    while pending:
        key = pending.pop()
        if key not in reachable:
            reachable.add(key)
            pending.extend(p for p in graph[key] if p.startswith("OAI."))
    require(reachable == set(graph), "extraneous dependency")
    print(f"{root} | {len(graph)} modules | {lines} lines | {reused} reused")
    for name in ("plan.json", "checks.jsonl"):
        print(digest((folder / name).read_bytes()), name)
    print("Verified ledger" + (" + sources" if source_root else "") + (" + local artifacts" if compiled else ""))


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("folder", type=Path)
    args.add_argument("--source-root", type=Path)
    args.add_argument("--compiled", action="store_true")
    args.add_argument("--entry", type=Path,
                      help="Lean assembly containing one unqualified OAI import per line")
    opts = args.parse_args()
    verify(opts.folder, opts.source_root, opts.compiled, opts.entry)
