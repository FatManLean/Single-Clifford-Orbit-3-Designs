#!/bin/sh
# SPDX-License-Identifier: CC-BY-4.0
# Run inside the repository's Lean directory, after copying the overlay.
set -eu
lake build CliffordOrbit.Generated CliffordOrbit.Scaled
lake env lean CheckFast.lean
