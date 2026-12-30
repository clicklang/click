#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
    echo "Usage: $0 /path/to/json-c-checkout {version|array-list|array-index|array-delete-tail|array-delete-invalid|string-length|string-data|string-getter|printbuf|printbuf-new|printbuf-append|encode-null|encode-boolean|encode-string-plain|encode-string-escapes|object-types|object-boolean-set|object-refcount|tokener-utf8|tokener-accessors|tokener-reset}" >&2
    exit 2
fi

integration_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
checkout=$1
sidecars=("$2.click")
sources_json=''
native_headers=0
case $2 in
    version)
        source_file=json_c_version.c
        source_options='{}'
        ;;
    array-list)
        source_file=arraylist.c
        source_options='{"projection": "dependency-closure", "functions": ["array_list_length"]}'
        ;;
    array-index)
        source_file=arraylist.c
        source_options='{"projection": "dependency-closure", "functions": ["array_list_get_idx"]}'
        sidecars=(array-index-out-of-range.click array-index-in-range.click)
        ;;
    array-delete-tail|array-delete-invalid)
        source_file=arraylist.c
        source_options='{"projection": "dependency-closure", "functions": ["array_list_del_idx"]}'
        ;;
    string-length)
        source_file=json_object.c
        source_options='{"projection": "dependency-closure", "functions": ["json_object_get_string_len"]}'
        sidecars=(string-length-null.click string-length-nonstring.click string-length.click)
        ;;
    string-getter)
        source_file=json_object.c
        source_options='{"projection": "dependency-closure", "functions": ["json_object_get_string"]}'
        sidecars=(string-getter-inline.click string-getter-heap.click)
        ;;
    string-data)
        source_file=json_object.c
        source_options='{"projection": "dependency-closure", "functions": ["get_string_component"]}'
        sidecars=(
            string-data-inline.click
            string-data-heap.click
            string-data-heap-payload.click
            string-data-const-inline-payload.click
            string-data-const-heap-payload.click
        )
        ;;
    printbuf)
        source_file=printbuf.c
        source_options='{"projection": "dependency-closure", "functions": ["printbuf_reset", "printbuf_free"]}'
        ;;
    printbuf-new)
        source_file=printbuf.c
        source_options='{"projection": "dependency-closure", "functions": ["printbuf_new"]}'
        ;;
    printbuf-append)
        source_file=printbuf.c
        source_options='{"projection": "dependency-closure", "functions": ["printbuf_memappend"]}'
        ;;
    encode-null)
        source_file=json_object.c
        source_options='{"projection": "dependency-closure", "functions": ["json_object_to_json_string_length"]}'
        ;;
    encode-boolean)
        sources_json='{"printbuf.c": {"projection": "dependency-closure", "functions": ["printbuf_reset", "printbuf_free"]}, "json_object.c": {"projection": "dependency-closure", "functions": ["json_object_boolean_to_json_string", "json_object_to_json_string_length"]}}'
        sidecars=(encode-boolean-top.click encode-boolean.click printbuf.click)
        ;;
    encode-string-plain)
        source_file=json_object.c
        source_options='{"projection": "dependency-closure", "functions": ["json_object_string_to_json_string"]}'
        ;;
    encode-string-escapes)
        source_file=json_object.c
        source_options='{"projection": "dependency-closure", "functions": ["json_escape_str"]}'
        ;;
    object-types)
        source_file=json_object.c
        source_options='{"projection": "dependency-closure", "functions": ["json_object_is_type", "json_object_get_type"]}'
        sidecars=(object-types.click object-types-null.click)
        ;;
    object-boolean-set)
        source_file=json_object.c
        source_options='{"projection": "dependency-closure", "functions": ["json_object_set_boolean"]}'
        sidecars=(object-boolean-set-null.click object-boolean-set-nonbool.click object-boolean-set.click)
        ;;
    object-refcount)
        source_file=json_object.c
        source_options='{"projection": "dependency-closure", "functions": ["json_object_get"]}'
        sidecars=(object-refcount-null.click object-refcount.click)
        ;;
    tokener-utf8)
        source_file=json_tokener.c
        source_options='{"projection": "dependency-closure", "functions": ["json_tokener_validate_utf8"]}'
        ;;
    tokener-accessors)
        source_file=json_tokener.c
        source_options='{"projection": "dependency-closure", "functions": ["json_tokener_get_error", "json_tokener_set_flags", "json_tokener_reset", "json_tokener_error_desc"]}'
        native_headers=1
        ;;
    tokener-reset)
        source_file=json_tokener.c
        source_options='{"projection": "dependency-closure", "functions": ["json_tokener_reset"]}'
        native_headers=1
        ;;
    *) echo "Unknown json-c proof: $2" >&2; exit 2 ;;
esac

if [[ -z $sources_json ]]; then
    sources_json="{\"$source_file\": $source_options}"
fi

revision=05180c1fa385eb39274cf0a17223da1b82832773
work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT
mkdir "$work_dir/source"
git -C "$checkout" archive "$revision" | tar -x -C "$work_dir/source"

cmake -S "$work_dir/source" -B "$work_dir/build" \
    -DCMAKE_C_COMPILER=/usr/bin/gcc -DBUILD_TESTING=OFF

if (( native_headers )); then
    python3 - "$work_dir/source/click.project.json" "$sources_json" <<'PYTHON'
import json, subprocess, sys
from pathlib import Path

args = ["-D_GNU_SOURCE", "-DJSON_C_DLL", "-I.", "-I../build"]
search = subprocess.run(
    ["/usr/bin/gcc", *args, "-E", "-x", "c", "-v", "-"],
    input="", text=True, capture_output=True, check=True,
).stderr.split("#include <...> search starts here:", 1)[1].split("End of search list.", 1)[0]
for path in search.splitlines():
    if path.strip():
        args.extend(["-isystem", path.strip()])

project = {
    "optimization": "-O0",
    "units": {
        "json_c": {
            "language": "c",
            "compiler": "/usr/bin/gcc",
            "env": {"PATH": "/usr/bin:/bin", "LC_ALL": "C"},
            "args": args,
            "sources": json.loads(sys.argv[2]),
        }
    },
}
Path(sys.argv[1]).write_text(json.dumps(project, indent=2) + "\n")
PYTHON
else
    cat > "$work_dir/source/click.project.json" <<JSON
{
  "target": "x86_64-unknown-linux-gnu",
  "mode": "userspace",
  "optimization": "-O0",
  "units": {
    "json_c": {
      "language": "c",
      "compiler": "/usr/bin/gcc",
      "env": {"PATH": "/usr/bin:/bin", "LC_ALL": "C"},
      "args": ["-D_GNU_SOURCE", "-DJSON_C_DLL", "-I.", "-I../build"],
      "sources": $sources_json
    }
  }
}
JSON
fi

for sidecar in "${sidecars[@]}"; do
    cp "$integration_dir/$sidecar" "$work_dir/source/$sidecar"
done
"${CLICK:-click}" capture "$work_dir/source/${sidecars[0]}"
for sidecar in "${sidecars[@]}"; do
    "${CLICK:-click}" verify --locked "$work_dir/source/$sidecar"
done
