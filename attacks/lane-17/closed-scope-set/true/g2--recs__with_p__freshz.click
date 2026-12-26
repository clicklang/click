import click::separation;
verifying "g2--recs__with_p__freshz.c";
resource recs(p: struct rec*) { if p != 0 { owns *p; owns p->data[0..p->len]; owns recs(p->next); } }
void f(struct rec* n, int32* q, int32* z) {
    owns recs(n);
    owns *q;
    requires n != 0;
    requires separate(recs(n), memory(*z));
} by {
    with (recs(n)) {
        step();
    }
    have separate(recs(n), memory(*z)) by { close(); }
    step();
    have separate(recs(n), memory(*z)) by { close(); }
    step_until(function.exit);
    close();
}
