import click::separation;
verifying "g6--fixed__with_then_swap__nest__other_FALSE.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, struct vec* m, int32* q, int32* z) {
owns R(n);
owns R(m);
owns *q;
requires separate(R(m), memory(*z));
ensures separate(R(m), memory(*z));
} by {
step_until(loop(0).entry);
loop {
invariant 0 <= k;
invariant k <= 3;
invariant separate(R(m), memory(*z));
decreases 3 - k;
owns R(n);
owns R(m);
owns *q;
maintain by {
step();
step();
loop {
invariant 0 <= i;
invariant i <= 2;
invariant 0 <= k;
invariant k < 3;
invariant separate(R(m), memory(*z));
decreases 2 - i;
owns R(n);
owns R(m);
owns *q;
maintain by {
with (R(n)) {
step();
}
with (R(n)) {
with (R(m)) {
step();
step();
step();
step();
}
}
step();
close();
}
}
step();
step();
close();
}
}
step_until(function.exit);
close();
}
