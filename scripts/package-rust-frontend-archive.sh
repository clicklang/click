#!/usr/bin/env bash
# The archive and checksum used by both release publication and its install test.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
output="${1:?usage: package-rust-frontend-archive.sh OUTPUT_DIRECTORY CHARON_BIN SYSROOT}"
charon_bin="${2:?missing Charon binary directory}"
sysroot="${3:?missing pinned sysroot}"
mkdir -p "$output"
output="$(cd "$output" && pwd -P)"
stage="$(mktemp -d "$output/.rust-frontend.XXXXXX")"
trap 'rm -rf "$stage"' EXIT
python3 scripts/package-rust-frontend.py "$stage/rust" \
    --charon-bin "$charon_bin" --sysroot "$sysroot" \
    --charon-license target/charon-source/LICENSE.md
cargo build --locked --release --bin cargo-click
cp "${CARGO_TARGET_DIR:-target}/release/cargo-click" "$stage/rust/bin/cargo-click"
host="$(python3 -c 'import json, sys; print(json.load(sys.stdin)["host"])' < "$stage/rust/frontend.json")"
archive="click-rust-frontend-$host.tar.gz"
COPYFILE_DISABLE=1 tar -czf "$output/$archive" -C "$stage" rust
cd "$output"
if command -v sha256sum >/dev/null; then
    sha256sum "$archive" > "$archive.sha256"
else
    shasum -a 256 "$archive" > "$archive.sha256"
fi
