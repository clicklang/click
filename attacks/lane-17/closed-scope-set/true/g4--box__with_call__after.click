import click::separation;
verifying "g4--box__with_call__after.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; fact 0 <= p->len; fact 1 <= p->cap; fact p->cap <= 1000; }
resource box(p: struct box*) { owns *p; owns vec(p->v); }
void touch(int32* x) { owns *x; } by { step_until(function.exit); close(); }
void f(struct box* n, int32* q, int32* z, int32 k) {
owns box(n);
owns *q;

requires separate(box(n), memory(*z));
ensures separate(box(n), memory(*z));
} by {
with (box(n)) {
step();
}
have separate(box(n), memory(*z)) by { close(); }
step();
have separate(box(n), memory(*z)) by { close(); }
step_until(function.exit);
close();
}
