import click::separation;
verifying "g2--tree__with_p__freshz.c";
resource tree(p: struct tn*) { if p != 0 { owns *p; owns tree(p->left); owns tree(p->right); } }
void f(struct tn* n, int32* q, int32* z) {
    owns tree(n);
    owns *q;
    requires n != 0;
    requires separate(tree(n), memory(*z));
} by {
    with (tree(n)) {
        step();
    }
    have separate(tree(n), memory(*z)) by { close(); }
    step();
    have separate(tree(n), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
