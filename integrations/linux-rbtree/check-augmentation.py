#!/usr/bin/env python3
"""Check writable size callbacks against the locked Linux translation unit."""

import argparse
import json
from pathlib import Path
import shutil
from string import Template
import subprocess
import tarfile
import tempfile
import textwrap

HERE = Path(__file__).resolve().parent
EXAMPLES = HERE.parents[1] / "examples/rbtree"
CALLBACKS = ("copy", "compute", "rotate", "propagate")
PROOFS = (
    "recompute_model", "rotate_model", "propagate_tree",
    "change_child", "rotate_set_parents", "reparent_call",
    "reparent_preserve_color_call",
    "valid_value", "model_unique", "erase_small", "erase_splice_leaf",
    "erase_leaf", "erase_only_child",
    "erase_pair", "packed_tag", "erase_repair", "erase_bridge", "erase_black",
    "erase_flips", "open_position", "erase_route", "erase_chain",
    "reparent_named",
    "insert", "insert_context_stop", "insert_flip_chain",
    "reparent_black", "insert_flip_single", "insert_flip_mirrored_single",
    "insert_flip_double", "insert_flip_mirrored_double",
    "rotation_transfers", "insert_double_transfer", "insert_mirrored_double_transfer",
    "insert_context_rotation", "insert_mirrored_context_rotation",
    "insert_context_double_rotation", "insert_mirrored_context_double_rotation",
    "insert_context_uncle_rotation", "insert_mirrored_context_uncle_rotation",
    "insert_context_double_middle_subtree_rotation",
    "insert_mirrored_context_double_middle_subtree_rotation",
)


def section(source, start, end):
    first = source.index(start)
    return source[first:source.index(end, first)].rstrip()


def flip_rotation(work, mirrored, double):
    """Check the same loop steps as the standalone proofs in one execution."""
    flips = (work / "rbtree_size_insert_flip_chain.click").read_text()
    side = "mirrored_" if mirrored else ""
    case = "double_transfer" if double else "context_uncle_rotation"
    rotation = (work / f"rbtree_size_insert_{side}{case}.click").read_text()
    template = Template((HERE / "insert-flip-rotation.click.template").read_text())

    # The four back edges execute unchanged. Carry the terminal plan and
    # compute the remaining focus/path instead of the no-rotation result.
    arms = flips.split("match at(iteration,state.chain) {", 1)[1]
    steps = arms[:arms.index("SizedFlipChain::Root =>")].strip("\n").rstrip()
    if steps.count("fold(sized_flip_chain_at(root), {") != 4:
        raise ValueError("Expected four flip continuations, each restoring the loop state")
    steps = steps.replace("sized_flip_allowed", "turn_allowed")
    steps = steps.replace("sized_flip_result", "turn_point")
    steps = steps.replace("fold(sized_flip_chain_at(root), {",
                          "fold(turn_at(root), { plan: old(state.plan), "
                          "repaired: SizedTree::Empty, whole_model: SizedTree::Empty,")

    outer, inner = ("Right", "Left") if mirrored else ("Left", "Right")
    # Reuse the rotation after opening p and g from the terminal path.
    # The loop already binds 'above' to the current node's parent.
    loop = rotation.split("maintain by {", 1)[1]
    body = section(loop, "= unfold(parent_tree);", "have path.model == old(state.context)")
    body = textwrap.dedent(body.split("\n", 1)[1]).replace("above", "grand_up")
    frame = "context_double_transfer" if double else side + "context_uncle"
    helpers = section(rotation, f"resource {frame}_node_frame", "void insert::__rb_insert(")
    if double:
        variant = "Double"
        fields = ("g, p, pivot, grand_up, pv, gv, far, m, mv, middle_left, middle_right, "
                  "nv, t, tv, tl, tr, u, uv, ul, ur, rest")
        middle = "SizedTree::Node(m, pivot, Color::Black, mv, middle_left, middle_right)"
        other = ("SizedTree::Node(t, pivot, Color::Black, tv, "
                 + ("tr, tl)" if mirrored else "tl, tr)"))
        children = ", ".join((other, middle) if mirrored else (middle, other))
        sibling = "far"
        uncle = "ur, ul" if mirrored else "ul, ur"
        middle_args = "middle_right, middle_left" if mirrored else "middle_left, middle_right"
        shape = ("sized_context_double_transfer_after(g, p, pivot, grand_up, pv, gv, far, "
                 f"m, mv, {middle_args}, nv, t, tv, tl, tr, u, uv, ul, ur)")
        helpers = section(rotation, "function sized_context_double_transfer_after",
                          "function sized_context_double_transfer_expected") + "\n\n" + helpers
        imports = ('import "rbtree_size_reparent_named.click";\n'
                   'import "rbtree_size_rotation_transfers.click";')
    else:
        variant = "Single"
        fields = ("g, p, pivot, grand_up, nv, pv, gv, m, mv, u, uv, left, right, "
                  "middle_left, middle_right, uncle_left, uncle_right, rest")
        children = "left, right"
        sibling = "SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right)"
        uncle = "uncle_left, uncle_right"
        shape = (f"sized_{side}context_uncle_after(g, p, m, u, pivot, grand_up, left, right, "
                 "middle_left, middle_right, uncle_left, uncle_right)")
        imports = ('import "rbtree_size_reparent_black.click";\n'
                   f'import "rbtree_size_insert_{side}uncle_model.click";')
        body = body.replace("step(insert::rb_set_parent_color,", "step(ReparentBlack,")

    types = dict.fromkeys(("g", "p", "pivot", "grand_up", "m", "u", "t"), "struct rb_node*")
    types.update(dict.fromkeys(("pv", "gv", "mv", "nv", "tv", "uv"), "int32"))
    types.update(dict.fromkeys(("far", "left", "right", "middle_left", "middle_right",
                                "uncle_left", "uncle_right", "tl", "tr", "ul", "ur"), "SizedTree"))
    types["rest"] = "SizedContext"
    arguments = ", ".join(types[name] for name in fields.split(", "))
    direction = inner if double else outer
    proof = template.substitute(
        variant=f"{variant}({arguments})", plan=f"TurnPlan::{variant}({fields})",
        focus=f"SizedTree::Node(pivot, p, Color::Red, nv, {children})",
        path=(f"SizedContext::{direction}(p, g, Color::Red, pv, {sibling}, "
              f"SizedContext::{outer}(g, grand_up, Color::Black, gv, "
              f"SizedTree::Node(u, g, Color::Black, uv, {uncle}), rest))"),
        shape=shape, result="second" if double else "checked", promoted="node" if double else "p",
        far_side=outer.lower() if double else inner.lower(), uncle_side=inner.lower(),
        reparent="reparent_sized" if double else "reparent_black",
        flip_helpers=section(flips, "resource sized_flip_chain_node_frame",
                             "resource sized_flip_chain_at").rsplit("}", 1)[0] + "}",
        rotation_imports=imports, rotation_helpers=helpers,
        continuations=steps, rotation_steps=textwrap.indent(body, " " * 44),
    )
    (work / f"rbtree_size_insert_flip_{side}{variant.lower()}.click").write_text(proof)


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
    for mirrored in (False, True):
        for double in (False, True):
            flip_rotation(work, mirrored, double)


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
