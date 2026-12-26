import click::separation;
verifying "g4--fixed__with_call__loop.c";
resource fixed(p: struct vec*) { owns *p; owns p->data[0..4]; }
void touch(int32* x) { owns *x; } by { step_until(function.exit); close(); }
void f(struct vec* n, int32* q, int32* z, int32 k) {
owns fixed(n);
owns *q;

requires separate(fixed(n), memory(*z));
ensures separate(fixed(n), memory(*z));
} by {
step_until(loop(0).entry);
loop {
invariant 0 <= i;
invariant i <= 3;
invariant separate(fixed(n), memory(*z));
decreases 3 - i;
owns *q;
owns fixed(n);
maintain by { with (fixed(n)) {
step();
}
step();
close(); }
}
step_until(function.exit);
close();
}
