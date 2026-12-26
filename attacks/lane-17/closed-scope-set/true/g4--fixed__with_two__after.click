import click::separation;
verifying "g4--fixed__with_two__after.c";
resource fixed(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, int32* q, int32* z, int32 k) {
owns fixed(n);
owns *q;

requires separate(fixed(n), memory(*z));
ensures separate(fixed(n), memory(*z));
} by {
with (fixed(n)) {
step();
step();
step();
}
have separate(fixed(n), memory(*z)) by { close(); }
step();
have separate(fixed(n), memory(*z)) by { close(); }
step_until(function.exit);
close();
}
