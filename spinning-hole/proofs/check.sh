#!/usr/bin/env bash
# Checks everything that this package claims. It needs elan (https://github.com/leanprover/elan), some gigabytes for Mathlib, and for the last step Linux with bubblewrap.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build
lake env lean Axioms.lean
# That the proofs prove word for word what Challenge.lean says, and that programs which others wrote apart from Lean find no fault in them.
lake comparator --paranoid
