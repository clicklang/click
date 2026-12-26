import click::separation;
verifying "g2--dlist__with_p__named.c";
resource dl(p: struct dn*, before: struct dn*) { if p != 0 { owns *p; owns dl(p->next, p); fact p->prev == before; } }
void f(struct dn* n, struct dn* n0, int32* q, int32* z) {
    owns dl(n, n0);
    owns *q;
    requires n != 0;
} by {
    with (dl(n, n0)) {
        step();
    }
    have separate(memory(*q), at(function.entry, dl(n, n0))) by { close(); }
    step();
    have separate(memory(*q), at(function.entry, dl(n, n0))) by { close(); }
    step_until(function.exit);
    close();
}
