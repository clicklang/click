import click::separation;
verifying "g4--box__with_two__contains.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; fact 0 <= p->len; fact 1 <= p->cap; fact p->cap <= 1000; }
resource box(p: struct box*) { owns *p; owns vec(p->v); }
void f(struct box* n, int32* q, int32* z, int32 k) {
owns box(n);
owns *q;

requires contains(box(n), memory(*z));
ensures contains(box(n), memory(*z));
} by {
with (box(n)) {
step();
step();
step();
}
step_until(function.exit);
close();
}
