import click::separation;
verifying "g5--fixed__with_callpeek__contains.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
int32 peek(int32* x) { views *x; } by { step_until(function.exit); close(); }
void f(struct vec* n, int32* q, int32* z, int32 k, int32* w, int32* d) {
owns R(n);
owns *q;
requires contains(R(n), memory(*z));
ensures contains(R(n), memory(*z));
} by {
with (R(n)) {
step();
step();
}
step_until(function.exit);
close();
}
