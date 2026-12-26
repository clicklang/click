import click::separation;
verifying "w.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, int32* q, int32* z) {
owns R(n);
owns *q;
requires separate(R(n), memory(*z)); ensures separate(at(function.entry, R(n)), memory(*z));
} by {
with (R(n)) { step(); }
step_until(function.exit);
close();
}
