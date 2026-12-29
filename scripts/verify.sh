#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# == 1 && $1 == --manifest ]]; then
  export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
  exec python3 -B scripts/check.py --manifest
fi
[[ $# == 0 ]] || { echo 'usage: scripts/verify.sh [--manifest]' >&2; exit 2; }
[[ $(uname -s) == Linux ]] || { echo 'Use the Linux verification VM (or pass --manifest for offline checks)' >&2; exit 2; }
export PATH="$HOME/.elan/bin:/opt/palomar/bin:/usr/local/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH
export JOBS=${VERIFY_JOBS:-2}
[[ $JOBS =~ ^([1-9]|[12][0-9]|3[0-2])$ ]] || { echo 'Set VERIFY_JOBS between 1 and 32' >&2; exit 2; }
exec python3 -B scripts/check.py
