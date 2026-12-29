#!/usr/bin/env bash
# Linux only. The independent checker is the one installed for Palomar.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
export PATH="$HOME/.elan/bin:/opt/palomar/bin:/usr/local/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH
[[ $(uname -s) == Linux && -x /opt/palomar/bin/con-ron ]] ||
  { echo 'Requires Linux with the Palomar con-ron installation' >&2; exit 2; }
mkdir -p .lake/audit
config=$(mktemp "$PWD/.lake/audit/comparator.XXXXXXXX")
trap 'unlink "$config"' EXIT
python3 -B - "$config" <<'PY'
import json
from pathlib import Path
import sys

cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
if set(cfg) != {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}:
    raise SystemExit("Unexpected submission configuration")
if (cfg["challenge_module"], cfg["solution_module"]) != ("Challenge", "Solution"):
    raise SystemExit("Unexpected module names")
if cfg["permitted_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
    raise SystemExit("Unexpected axiom list")
if not cfg["theorem_names"]:
    raise SystemExit("Missing compared theorems")
cfg["external_kernels"] = {"con-ron": ["/opt/palomar/bin/con-ron", "--jobs=2", "--verified"]}
Path(sys.argv[1]).write_text(json.dumps(cfg, indent=2), encoding="utf-8")
PY

lake comparator --config "$config"
