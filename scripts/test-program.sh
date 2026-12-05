#!/usr/bin/env bash
# LiteSVM tests against the built .so files (signature checks off, test addresses only).
set -euo pipefail
cd "$(dirname "$0")/../program/tests"
cargo run --quiet --bin pt-tests
cargo run --quiet --bin token
