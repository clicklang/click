#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

if [[ $# != 1 ]]; then
    echo "Usage: $0 /path/to/cJSON-checkout" >&2
    exit 2
fi

integration_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT
checkout=$1
failed=()

verify_build() {
    local symbols=$1
    shift
    local root="$work_dir/$symbols"
    mkdir -p "$root/source"
    git -C "$checkout" archive c859b25da02955fef659d658b8f324b5cde87be3 | tar -x -C "$root/source"

    cmake -S "$root/source" -B "$root/build" -DENABLE_PUBLIC_SYMBOLS="$symbols" \
        -DCMAKE_C_COMPILER=/usr/bin/gcc -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
    cmake --build "$root/build" --target cjson

    python3 - "$root" "$symbols" <<'PYTHON'
import json
from pathlib import Path
import shlex
import subprocess
import sys

root = Path(sys.argv[1])
source = root / "source" / "cJSON.c"
entries = json.loads((root / "build" / "compile_commands.json").read_text())
[entry] = [entry for entry in entries if Path(entry["file"]) == source]
compiler, *flags = shlex.split(entry["command"])
forwarded = {"-std=c89", "-fPIC", "-fstack-protector-strong", "-fvisibility=hidden"}
args = [flag for flag in flags if flag.startswith("-D") or flag in forwarded]
public_symbols = sys.argv[2] == "ON"
if "-std=c89" not in args or ("-fvisibility=hidden" in args) != public_symbols:
    sys.exit("Unexpected language mode or visibility in the cJSON compile command")

if public_symbols:
    functions = [
        "cJSON_IsInvalid", "cJSON_IsFalse", "cJSON_IsTrue", "cJSON_IsBool",
        "cJSON_IsNull", "cJSON_IsNumber", "cJSON_IsString", "cJSON_IsArray",
        "cJSON_IsObject", "cJSON_IsRaw", "cJSON_GetStringValue",
        "parse_string", "buffer_skip_whitespace", "parse_hex4", "utf16_literal_to_utf8",
    ]
else:
    functions = ["cJSON_New_Item", "ensure"]

search = subprocess.run(
    [compiler, *args, "-E", "-x", "c", "-v", "-"],
    input="", text=True, capture_output=True, check=True,
).stderr.split("#include <...> search starts here:", 1)[1].split("End of search list.", 1)[0]
for path in search.splitlines():
    if path.strip():
        args.extend(["-isystem", path.strip()])

project = {
    "optimization": "-O0",
    "units": {
        "cjson": {
            "language": "c",
            "compiler": compiler,
            "env": {"PATH": "/usr/bin:/bin", "LC_ALL": "C"},
            "args": args,
            "sources": {
                "cJSON.c": {
                    "projection": "dependency-closure",
                    "functions": functions,
                },
            },
        },
    },
}
(root / "source" / "click.project.json").write_text(json.dumps(project, indent=2) + "\n")
PYTHON

    cp "$integration_dir"/cjson-*.click "$root/source/"
    "${CLICK:-click}" capture "$root/source/cjson-$1.click"
    # Name each failing sidecar so one failure does not hide the others.
    local sidecar
    for sidecar in "$@"; do
        "${CLICK:-click}" verify --locked "$root/source/cjson-$sidecar.click" 2>&1 |
            tee "$work_dir/cjson-$sidecar.click.log" || failed+=("cjson-$sidecar.click")
    done
}

verify_build ON types-null types-tag byte-cursors parse-string-empty parse-string-unescaped \
    parse-string-nonquote parse-string-unterminated parse-string-scan-failure \
    escape-bytes parse-string-escape-run parse-string-mixed string-tokens parse-string-tokens parse-string-simple-escape parse-string-prefixed-escape \
    parse-string-unicode parse-string-unicode-truncated parse-string-prefixed-unicode \
    parse-string-unicode-{one-byte,two-byte,three-byte,pair,lone-surrogate,invalid-pair} \
    parse-string-invalid-escape parse-string-partial-cleanup parse-string-allocation-failure \
    buffer-skip-whitespace parse-hex4 utf16-short utf16-literal-to-utf8

# The default hidden visibility requires explicitly visible libc declarations.
# Use the upstream CMake option for ordinary visibility for these libc callers.
verify_build OFF new-item ensure-preallocated

if (( ${#failed[@]} )); then
    # Repeat why: later proofs and the second build have scrolled it out of
    # the tail that `scripts/integrations.sh` prints.
    for sidecar in "${failed[@]}"; do
        echo "== $sidecar"
        head -n 25 "$work_dir/$sidecar.log"
    done >&2
    echo "failed: ${failed[*]}" >&2
    exit 1
fi
