#!/usr/bin/env python3
"""Check writable size callbacks against the locked Linux translation unit."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
EXAMPLES = HERE.parents[1] / "examples/rbtree"
CALLBACKS = ("copy", "compute", "rotate", "propagate")
PROOFS = (
    "recompute_model", "rotate_model", "propagate_tree",
    "change_child", "rotate_set_parents", "reparent_call",
    "reparent_preserve_color_call",
    "valid_value", "erase_pair", "packed_tag", "reparent_named",
    "insert", "insert_context_stop", "insert_flip_chain",
    "rotation_transfers", "insert_double_transfer", "insert_mirrored_double_transfer",
    "insert_context_rotation", "insert_mirrored_context_rotation",
    "insert_context_double_rotation", "insert_mirrored_context_double_rotation",
    "insert_context_uncle_rotation", "insert_mirrored_context_uncle_rotation",
    "insert_context_double_middle_subtree_rotation",
    "insert_mirrored_context_double_middle_subtree_rotation",
)


def prepare(work, compiler):
    with tarfile.open(HERE / "input-closure.tar.gz") as archive:
        archive.extractall(work / "inputs", filter="data")
    shutil.copytree(HERE / ".click/captures", work / ".click/captures")
    project = json.loads((HERE / "click.project.json").read_text())
    project["units"]["size"] = {
        "language": "c",
        "root": "rbtree",
        "compiler": compiler,
        "args": ["-std=gnu11", "-Dint32=int"],
        "sources": {f"rbtree-augmented/rbtree_size_{name}.c": {} for name in CALLBACKS},
    }
    (work / "click.project.json").write_text(json.dumps(project))
    for folder in ("rbtree-model", "rbtree-insert", "rbtree-augmented"):
        shutil.copytree(EXAMPLES / folder, work / "rbtree" / folder)
    for src in (EXAMPLES / "rbtree-augmented").glob("*.click"):
        proof = src.read_text().replace('verifying "rb_insert_augmented.c"',
                                        'verifying "inputs/lib/rbtree.c"')
        proof = proof.replace('verifying "rbtree_size_', 'verifying "rbtree/rbtree-augmented/rbtree_size_')
        proof = proof.replace('import "../rbtree-model/', 'import "rbtree/rbtree-model/')
        (work / src.name).write_text(proof)
    # Reuse the checked packed-word helper without importing a second tree model.
    helpers = (HERE / "rbtree_helpers.click").read_text()
    start = helpers.index("void rb_set_parent_color(")
    end = helpers.index("\n}\n", start) + 2
    tag = helpers[start:end].replace("void rb_set_parent_color(", "void insert::rb_set_parent_color(")
    (work / "rbtree_size_packed_tag.click").write_text(
        'verifying "inputs/lib/rbtree.c" as insert;\nimport click::integer;\n' + tag + "\n"
    )
    for src in HERE.glob("*.click.in"):
        shutil.copyfile(src, work / src.stem)
    subprocess.run(["patch", "--batch", "--fuzz=0", "-p0", "-i",
                    HERE / "size-kbuild.patch"], cwd=work, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--click", default="click")
    parser.add_argument("--cc", default="/usr/bin/gcc")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        prepare(work, args.cc)
        for name in CALLBACKS + PROOFS:
            source = work / f"rbtree_size_{name}.click"
            print(f"Checking {source.name}", flush=True)
            # Only the standalone example callbacks need fresh compiler output.
            mode = [] if name in CALLBACKS else ["--locked"]
            subprocess.run([args.click, "verify", *mode, source], check=True)


if __name__ == "__main__":
    main()
