#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake env lean --version
lake build
lake env lean Audit.lean
lake env lean Tests.lean
echo "Executable tests passed."
lake env lean examples/DegreeDrop.lean
echo "Specialization examples passed."
# Loading many copies of the Mathlib environment at once can exhaust memory.
LEAN_NUM_THREADS="${REPLAY_THREADS:-3}" lake env leanchecker --verbose FairPCA
echo "Kernel replay passed."
