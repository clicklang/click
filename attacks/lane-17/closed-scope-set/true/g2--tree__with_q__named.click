import click::separation;
verifying "g2--tree__with_q__named.c";
resource tree(p: struct tn*) { if p != 0 { owns *p; owns tree(p->left); owns tree(p->right); } }
void f(struct tn* n, int32* q, int32* z) {
    owns tree(n);
    owns *q;
    requires n != 0;
} by {
    with (tree(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, tree(n))) by { close(); }
    step();
    have separate(memory(*q), at(function.entry, tree(n))) by { close(); }
    step_until(function.exit);
    close();
}
