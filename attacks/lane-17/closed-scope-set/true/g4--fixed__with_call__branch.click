import click::separation;
verifying "g4--fixed__with_call__branch.c";
resource fixed(p: struct vec*) { owns *p; owns p->data[0..4]; }
void touch(int32* x) { owns *x; } by { step_until(function.exit); close(); }
void f(struct vec* n, int32* q, int32* z, int32 k) {
owns fixed(n);
owns *q;

requires separate(fixed(n), memory(*z));
ensures separate(fixed(n), memory(*z));
} by {
if k != 0 {
 step();
with (fixed(n)) {
step();
}
step_until(function.exit);
close();
} else {
step_until(function.exit);
close();
}
}
