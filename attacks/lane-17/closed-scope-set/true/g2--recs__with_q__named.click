import click::separation;
verifying "g2--recs__with_q__named.c";
resource recs(p: struct rec*) { if p != 0 { owns *p; owns p->data[0..p->len]; owns recs(p->next); } }
void f(struct rec* n, int32* q, int32* z) {
    owns recs(n);
    owns *q;
    requires n != 0;
} by {
    with (recs(n)) {
        step();
    }
    have separate(memory(*q), at(function.entry, recs(n))) by { close(); }
    step();
    have separate(memory(*q), at(function.entry, recs(n))) by { close(); }
    step_until(function.exit);
    close();
}
