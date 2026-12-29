#!/usr/bin/env python3
"""Clean single-pass verification and offline manifest audit for plaquette-dwave-bkt-lean.

Usage:
  Linux full build + axiom + inventory pass (via scripts/verify.sh):
    VERIFY_JOBS=3 ./scripts/verify.sh
  Offline static, non-comment Lean SHA-256, generator, and manifest audit (no Lean / .lake):
    python3 -B scripts/check.py --manifest
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
AX = ["propext", "Classical.choice", "Quot.sound"]
PERSON = dict(name="Kou Misaki", github="takkyu2", orcid="0009-0002-7439-7066")
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
VM_NONCOMMENT_LEAN_SHA = "9ad21840b6782c90c6e85c36a742fd633bca75c25ec75b0cf0d13a7333465807"
LOCK = {
    "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "lakefile.toml": "f799fa99db36d73d6ad914f41a37188b72068b1dfdf4a80c80f886856cb38d75",
    "lake-manifest.json": "0c52e7612f687528e5fd6211be29b4301a7b201320f2b6347cce547ee3bc1879",
}
CASES = (
    ("tables", ["scripts/frames.py", "tables"], "Plaquette/Tables.lean"),
    ("checked", ["scripts/frames.py", "checked"], "Plaquette/Checked.lean"),
    ("eframes", ["scripts/eframes.py"], "Plaquette/EData.lean"),
    ("moments", ["scripts/moments.py"], "reference/moments.out"),
)
BAN = re.compile(r"\b(sorry|sorryAx|admit|axioms?|native_decide|ofReduceBool|ofReduceNat|"
                 r"implemented_by|extern|unsafe|partial|run_tac|run_cmd|elab|macro|"
                 r"compiler_ignore|trustCompiler|debug.skipKernelTC)\b")
LEAN = ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]


def require(cond, msg):
    if not cond:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def metadata(path):
    def unique(pairs):
        d = dict(pairs)
        require(len(d) == len(pairs), f"Duplicate key in {path}")
        return d
    return json.loads(read(path), object_pairs_hook=unique)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def strip_comments(src):
    out = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", out)


def checkout():
    for parent, dirs, files in os.walk("."):
        dirs[:] = sorted(d for d in dirs if d not in {".lake", ".git", "__pycache__"}
                         and Path(parent, d) != Path("checkpoint"))
        for d in dirs:
            require(not Path(parent, d).is_symlink(), f"Directory symlink in {parent}")
        for name in sorted(files):
            if name not in {".git", ".DS_Store"} and not name.endswith(".pyc"):
                p = Path(parent, name)
                require(p.is_file() and not p.is_symlink(), f"Unexpected file type {p}")
                yield p


def manifest(files):
    return "".join(f"{digest(p)}  {p}\n" for p in sorted(files))


def noncomment_manifest(files):
    return "".join(
        f"{hashlib.sha256(strip_comments(read(p)).encode('utf-8')).hexdigest()}  {p}\n"
        for p in sorted(files)
    )


def static_pins():
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Toolchain mismatch")
    for path, sha in LOCK.items():
        require(digest(path) == sha, f"Unexpected {path}")
    packages = metadata("lake-manifest.json")["packages"]
    require([(p["inputRev"], p["rev"]) for p in packages if p["name"] == "mathlib"] ==
            [("v4.36.0", MATHLIB)], "Mathlib pin mismatch")
    return packages


def versions(jobs):
    require(sys.platform == "linux" and 1 <= jobs <= 32, "Use scripts/verify.sh under Linux")
    require(os.environ["LEAN_NUM_THREADS"] == "1", "Unexpected Lean thread count")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require(version.startswith("Lean (version 4.36.0,") and
            "commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Lean mismatch")
    packages = static_pins()
    for dep in packages:
        path = Path(".lake/packages", dep["name"])
        git = ["git", "--no-optional-locks", "-C", path]
        rev = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        require(rev == dep["rev"], f"Wrong revision of {path}")
        subprocess.run([*git, "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
        extra = subprocess.check_output([*git, "ls-files", "--others", "--exclude-standard", "--", "*.lean"])
        require(not extra, f"Untracked Lean sources in {path}")
    print(f"Package pins checked for {len(packages)} dependencies.", flush=True)


def validate_targets():
    cfg = metadata("comparator.json")
    names = cfg["theorem_names"]
    require(names and len(names) == len(set(names)), "Duplicate or missing targets")
    require(cfg == {"theorem_names": names, "challenge_module": "Challenge",
                    "solution_module": "Solution", "permitted_axioms": AX},
            "Unexpected comparator configuration")
    meta = metadata("formalization.yaml")
    require(meta["version"] == "v0.4" and meta["alignment"]["targets"] == names and
            meta["project"]["license"] == "Apache-2.0", "Metadata discrepancy")
    require(meta["project"]["authors"] == [PERSON] and
            meta["project"]["responsible_maintainers"] == [PERSON],
            "Author or maintainer metadata mismatch")
    s = meta["status"]
    require(s["sorry_count"] == s["sorry_in_definitions"] == 0 and s["axioms"] == AX and
            s["main_results"] == [dict(declaration=n, file="Solution.lean", sorry_count=0,
                                       axioms=AX, comparator_config="comparator.json",
                                       literature_dependencies=[]) for n in names], "Status discrepancy")
    ch = read("Challenge.lean")
    body = read("Plaquette/Physical.lean")
    require(ch.startswith(body) and body.startswith("module\n\npublic import Mathlib\n") and
            re.findall(r"^(?:public )?import (\S+)", ch, re.M) == ["Mathlib"],
            "Independent model or imports changed")
    require(len(ch.splitlines()) <= 1000 and len(ch.encode()) <= 102400, "Challenge too large")
    targets = re.findall(r"^theorem (\w+) : (Spec\.Result\.\w+) := by sorry$", ch, re.M)
    require(["Plaquette.Result." + n for n, _ in targets] == names, "Inconsistent theorem names")
    lines = [f"theorem {n} : {kind} := by sorry" for n, kind in targets]
    require(ch == body + "\nnamespace Plaquette.Result\n\n" + "\n".join(lines) +
            "\n\nend Plaquette.Result\n", "Unexpected Challenge tail")
    answer = read("Solution.lean")
    require(re.findall(r"^theorem (\w+) : (Spec\.Result\.\w+) := \S+$", answer, re.M) == targets,
            "Wrong theorem type or missing solution")
    require(read("Axioms.lean") == "module\n\nimport Solution\n\n" +
            "".join(f"#print axioms {n}\n" for n in names), "Axiom inventory mismatch")
    print(f"Challenge {len(ch.splitlines())} lines, {len(ch.encode())} bytes. "
          f"Direct comparisons {len(names)}.", flush=True)
    return names, lines


def audit(files, lines):
    total = sum(p.stat().st_size for p in files)
    require(total <= 524288000, f"Project too large ({total} bytes)")
    require(Path("formalization.yaml").stat().st_size <= 256*1024, "Oversize metadata")
    require(not Path("lakefile.lean").exists(), "Use the pinned lakefile.toml")
    nodes = [Path("Challenge.lean"), Path("Solution.lean"), *sorted(Path("Plaquette").glob("*.lean"))]
    lean = [p for p in files if p.suffix == ".lean"]
    require(set(lean) == set(nodes) | {Path("Axioms.lean"), Path("scripts/Inventory.lean")},
            "Unexpected Lean source in checkout")
    lean_sha = hashlib.sha256(manifest(lean).encode()).hexdigest()
    nc_sha = hashlib.sha256(noncomment_manifest(lean).encode()).hexdigest()
    require(nc_sha == VM_NONCOMMENT_LEAN_SHA,
            f"Non-comment Lean SHA256 drift: {nc_sha} != {VM_NONCOMMENT_LEAN_SHA}")
    print(f"Checkout {total} bytes, {len(files)} files, {len(lean)} Lean files.", flush=True)
    print("Lean SHA256", lean_sha, flush=True)
    print("Non-comment Lean SHA256", nc_sha, flush=True)
    graph = {}
    for p in lean:
        src = read(p)
        require(src.startswith("module\n") and len(src.splitlines()) <= 10000,
                f"Module header or line limit in {p}")
        if p not in nodes:
            continue
        code = src
        if p.name == "Challenge.lean":
            for line in lines:
                code = code.replace(line, "", 1)
        code = strip_comments(code)
        match = BAN.search(code)
        require(not match, f"Prohibited token in {p}: {match and match[0]}")
        deps = re.findall(r"^(?:public |meta |private )*import (\S+)", src, re.M)
        require(all(d == "Mathlib" or d.startswith(("Mathlib.", "Plaquette.")) for d in deps),
                f"Unexpected import in {p}")
        graph[p] = {Path(d.replace(".", "/") + ".lean") for d in deps if d.startswith("Plaquette.")}
    require(set().union(*graph.values()) <= set(graph), "Missing local import")
    return graph


def check_generators():
    for label, args, ref in CASES:
        proc = subprocess.run([sys.executable, "-B", *args], capture_output=True, check=True)
        require(len(proc.stderr) == 0, f"Diagnostics in {label}")
        require(proc.stdout == Path(ref).read_bytes(), f"Generator output mismatch on {ref}")
        print("cmp OK", ref, flush=True)


def check_saved_manifest():
    path = Path("reference/verification/sources.sha256")
    if not path.exists():
        return
    entries = {}
    for line in read(path).splitlines():
        if not line.strip():
            continue
        h, rel = line.split("  ", 1)
        p = Path(rel)
        require(p.is_file(), f"Missing manifest entry {rel}")
        require(digest(p) == h, f"Digest mismatch for {rel}")
        entries[rel] = h
    print(f"Manifest OK ({len(entries)} recorded digests in {path}).", flush=True)


def run(logs, label, command):
    out = logs / (label + ".out")
    err = logs / (label + ".err")
    out.parent.mkdir(exist_ok=True, parents=True)
    with out.open("xb") as stdout, err.open("xb") as stderr:
        status = subprocess.run(command, stdout=stdout, stderr=stderr, stdin=subprocess.DEVNULL).returncode
    if status:
        raise SystemExit(f"Failed {label} ({status})\n{read(out)[-4000:]}\n{read(err)[-4000:]}")
    return out, err


def schedule(pool, lib, logs, graph, statements, jobs):
    """Give priority to long dependency chains, retaining stable output order."""
    children = {p: [] for p in graph}
    remaining = {p: len(deps) for p, deps in graph.items()}
    for p, deps in graph.items():
        for d in deps:
            children[d].append(p)
    order = []
    pending = set(graph)
    while pending:
        ready = sorted(p for p in pending if not (graph[p] & pending))
        require(ready, "Cycle in imports")
        order.extend(ready)
        pending.difference_update(ready)
    depth = {}
    for p in reversed(order):
        depth[p] = 1 + max((depth[c] for c in children[p]), default=0)
    print(f"Fresh build of {len(order)} modules, longest chain {max(depth.values())}.", flush=True)
    queue = [(-depth[p], p) for p in order if remaining[p] == 0]
    heapq.heapify(queue)
    running = {}
    results = {}
    done = 0
    while running or queue:
        while queue and len(running) < jobs:
            _, p = heapq.heappop(queue)
            obj = (lib / p).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            job = [*LEAN, "-o", str(obj), str(p)]
            running[pool.submit(run, logs, str(p), job)] = p
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for task in sorted(finished, key=running.get):
            p = running.pop(task)
            results[p] = task.result()
            for c in children[p]:
                remaining[c] -= 1
                if remaining[c] == 0:
                    heapq.heappush(queue, (-depth[c], c))
        done += len(finished)
        if done // 50 != (done - len(finished)) // 50 or done == len(graph):
            print(f"Built {done}/{len(graph)}", flush=True)
    require(done == len(graph), "Incomplete build")
    for p in order:
        out, err = results[p]
        msg = read(out) + read(err)
        if p.name == "Challenge.lean":
            lines = read(p).splitlines()
            expected = [f"{p}:{lines.index(s)+1}:8: warning: declaration uses `sorry`" for s in statements]
            require(msg.splitlines() == expected, f"Unexpected Challenge diagnostics\n{msg}")
        elif msg:
            require("warning:" not in msg and "sorry" not in msg, f"Unexpected warnings in {p}\n{msg}")
            print(f"{p}\n{msg}", flush=True)


def sorted_axioms(out, targets, dest):
    records = []
    for line in re.sub(r",\n[ \t]+", ", ", read(out)).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m, f"Bad axiom output: {line}")
        used = ["Classical.choice" if a == "choice" else a for a in m[2].split(", ")]
        require(sorted(used) == sorted(AX), f"Wrong axioms: {line}")
        records.append(m[1])
    require(records == targets, "Incorrect axiom coverage or order")
    dest.write_text("".join(n + " " + " ".join(AX) + "\n" for n in records), encoding="utf-8")


def build(work, graph, names, statements, jobs):
    lib, logs = work / "lib", work / "logs"
    lib.mkdir()
    logs.mkdir()
    lake = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    paths = [p for p in lake.split(os.pathsep) if p and
             Path(p).resolve() != ROOT / ".lake/build/lib/lean"]
    for p in paths:
        for item in ("Plaquette", "Solution.olean", "Challenge.olean"):
            require(not (Path(p) / item).exists(), f"Project artifacts on external path {p}")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(lib.resolve()), *paths])
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    dylib = prefix / "lib" / "lean" / "libLake_shared.so"
    mods = work / "modules.txt"
    mods.write_text("".join(".".join(p.with_suffix("").parts) + "\n" for p in sorted(graph)
                            if p != Path("Challenge.lean")), encoding="utf-8")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pairs = []
        tasks = [pool.submit(run, logs, n, [sys.executable, "-B", *args]) for n, args, _ in CASES]
        for task, (label, _, ref) in zip(tasks, CASES):
            out, err = task.result()
            require(err.stat().st_size == 0, f"Diagnostics in {err}")
            pairs.append((out, ref))
        for out, ref in pairs:
            subprocess.run(["cmp", ref, out], check=True)
            print("cmp OK", ref, flush=True)
        schedule(pool, lib, logs, graph, statements, jobs)
        out, err = run(logs, "axioms-raw", [*LEAN, "Axioms.lean"])
        require(err.stat().st_size == 0, f"Diagnostics in {err}")
        normalized = logs / "axioms.out"
        sorted_axioms(out, names, normalized)
        subprocess.run(["cmp", "reference/axioms.out", normalized], check=True)
        print(f"cmp OK reference/axioms.out, {len(names)} direct targets", flush=True)
        result, err = run(logs, "inventory", [*LEAN, f"--load-dynlib={dylib}", "--run",
                                              "scripts/Inventory.lean", str(mods)])
        require(err.stat().st_size == 0, f"Diagnostics in {err}")
        print(read(result), end="", flush=True)


def main():
    start = time.monotonic()
    if len(sys.argv) == 2 and sys.argv[1] == "--manifest":
        packages = static_pins()
        print(f"Static package manifest checked ({len(packages)} pinned dependencies).", flush=True)
        _, statements = validate_targets()
        files = list(checkout())
        audit(files, statements)
        check_generators()
        check_saved_manifest()
        print(f"All offline checks passed in {time.monotonic()-start:.2f} s.", flush=True)
        return
    require(len(sys.argv) == 1, "Use scripts/verify.sh or scripts/check.py --manifest")
    jobs = int(os.environ["JOBS"])
    versions(jobs)
    names, statements = validate_targets()
    files = list(checkout())
    graph = audit(files, statements)
    inputs = manifest(files)
    work = Path(tempfile.mkdtemp(dir=".lake", prefix="verify-"))
    (work / "sources.sha256").write_text(inputs, encoding="utf-8")
    print(f"One build pass, {jobs} workers, one Lean thread each. Logs {work}/logs", flush=True)
    build(work, graph, names, statements, jobs)
    require(inputs == manifest(checkout()), "Inputs changed during verification")
    print(f"All local checks passed in {time.monotonic()-start:.1f} s.", flush=True)


if __name__ == "__main__":
    main()
