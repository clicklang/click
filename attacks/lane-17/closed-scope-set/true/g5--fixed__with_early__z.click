import click::separation;
verifying "g5--fixed__with_early__z.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, int32* q, int32* z, int32 k, int32* w, int32* d) {
owns R(n);
owns *q;
requires separate(R(n), memory(*z));
ensures separate(R(n), memory(*z));
} by {
if k != 0 {
step();
with (R(n)) {
step();
}
step_until(function.exit);
close();
} else {
step();
step();
with (R(n)) {
step();
step();
}
step_until(function.exit);
close();
}
}
