import click::separation;
verifying "g6--splitf__arm__nest__other_FALSE.c";
resource R(p: struct vec*) { field cap: int32; owns p->data; owns p->len; owns p->cap; owns p->data[0..4]; fact p->cap == cap; }
void f(struct vec* n, struct vec* m, int32* q, int32* z) {
owns l: R(n);
owns l2: R(m);
owns *q;
requires separate(l2, memory(*z));
ensures separate(l2, memory(*z));
} by {
step_until(loop(0).entry);
loop {
invariant 0 <= k;
invariant k <= 3;
invariant separate(l2, memory(*z));
decreases 3 - k;
owns l: R(n);
owns l2: R(m);
owns *q;
maintain by {
step();
step();
loop {
invariant 0 <= i;
invariant i <= 2;
invariant 0 <= k;
invariant k < 3;
invariant separate(l2, memory(*z));
decreases 2 - i;
owns l: R(n);
owns l2: R(m);
owns *q;
maintain by {
if i == 1 {
step();
unfold(l);
unfold(l2);
step();
step();
step();
step();
fold(l2);
fold(l);
} else {
step();
unfold(l);
step();
fold(l);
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
