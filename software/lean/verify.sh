#!/usr/bin/env sh
set -eu
# The Lake files are at the top of the repository.
cd "$(dirname "$0")/../.."
lean --version
lake exe cache get
lake build Stability
lake env lean -DwarningAsError=true software/lean/Audit.lean
lake env lean -DwarningAsError=true software/lean/Statements.lean
