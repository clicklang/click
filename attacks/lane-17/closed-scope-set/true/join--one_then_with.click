import click::separation;
verifying "join--one_then_with.c";
resource R(p: struct vec*) { owns *p; owns *p->data; }
void f(struct vec* n, int32* q, int32* z) {
owns R(n); owns *q;
requires aligned(n, 8);
requires separate(R(n), memory(*z));
ensures separate(R(n), memory(*z));
} by {
branch { true => { with (R(n)) { step(); } } false => { } } with (R(n)) { step(); }
step_until(function.exit); close();
}
