#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
lean --version
lake exe cache get
lake build Stability
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Statements.lean
