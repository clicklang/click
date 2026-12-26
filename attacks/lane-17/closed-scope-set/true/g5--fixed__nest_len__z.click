import click::separation;
verifying "g5--fixed__nest_len__z.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, struct vec* m, int32* q, int32* z, int32 k, int32* w, int32* d) {
owns R(n);
owns R(m);
owns *q;
requires separate(R(n), memory(*z));
requires separate(R(m), memory(*z));
ensures separate(R(n), memory(*z));
ensures separate(R(m), memory(*z));
} by {
with (R(n)) {
with (R(m)) {
step();
step();
step();
}
}
step_until(function.exit);
close();
}
