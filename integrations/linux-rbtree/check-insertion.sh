#!/usr/bin/env bash
# Exercise the two public contracts together without changing the pinned capture.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/inputs"
tar -xzf "$here/input-closure.tar.gz" -C "$work/inputs"
cp "$here"/*.click "$here/click.project.json" "$work/"
if [[ -n ${CC:-} ]]; then
    python3 - "$work/click.project.json" "$CC" <<'PY'
import json
from pathlib import Path
import sys

path = Path(sys.argv[1])
project = json.loads(path.read_text())
project["units"]["linux"]["compiler"] = sys.argv[2]
path.write_text(json.dumps(project))
PY
fi

cat >> "$work/inputs/lib/rbtree.c" <<'C'

void insert_test(struct rb_node *node, struct rb_node *parent,
                 struct rb_node **slot, struct rb_root *root)
{
    rb_link_node(node, parent, slot);
    rb_insert_color(node, root);
}
C

cat > "$work/insert_test.click" <<'CLICK'
verifying "inputs/lib/rbtree.c";
import "rbtree_link.click";

void insert_test(struct rb_node* node, struct rb_node* parent,
                 struct rb_node** slot, struct rb_root* root) {
    consumes hole: ctx_at(0, root);
    requires ctx_node_is(hole.model, parent) == 1;
    requires insert_side(hole.model) == 0 implies slot == &root->rb_node;
    requires insert_side(hole.model) == 1 implies slot == &parent->rb_left;
    requires insert_side(hole.model) == 2 implies slot == &parent->rb_right;
    requires ctx_consistent(hole.model, RbTree::Empty, 0) == 1;
    requires ctx_rb(hole.model, black_height(RbTree::Empty), Color::Black) == 1;
    requires node != 0;
    requires aligned(node, 8);
    consumes uninitialized(node->__rb_parent_color);
    consumes uninitialized(node->rb_left);
    consumes uninitialized(node->rb_right);
    produces tree: rb_root_at(root);
    ensures rb_inorder(tree.model) == rb_inorder(plug(old(hole.model), rb_leaf(node, parent)));
    ensures is_rb_root(tree.model) == 1;
    ensures rb_tree_parent_consistent(tree.model) == 1;
} by {
    let { frame: frame } = open_insert_slot(root, parent, slot, { c: hole });
    let { leaf: leaf } = step(rb_link_node);
    let { c: c } = close_insert_slot(root, parent, slot, node, { frame: frame, t: leaf });
    let { tree: tree } = step(rb_insert_color, { c: c, t: leaf });
    step();
    reveal(rb_leaf(node, parent));
    close();
}
CLICK

"${CLICK:-click}" verify "$work/insert_test.click"
