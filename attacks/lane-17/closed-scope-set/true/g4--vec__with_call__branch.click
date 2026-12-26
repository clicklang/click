import click::separation;
verifying "g4--vec__with_call__branch.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; fact 0 <= p->len; fact 1 <= p->cap; fact p->cap <= 1000; }
void touch(int32* x) { owns *x; } by { step_until(function.exit); close(); }
void f(struct vec* n, int32* q, int32* z, int32 k) {
owns vec(n);
owns *q;

requires separate(vec(n), memory(*z));
ensures separate(vec(n), memory(*z));
} by {
if k != 0 {
 step();
with (vec(n)) {
step();
}
step_until(function.exit);
close();
} else {
step_until(function.exit);
close();
}
}
