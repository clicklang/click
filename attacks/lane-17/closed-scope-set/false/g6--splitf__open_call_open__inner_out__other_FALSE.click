import click::separation;
verifying "g6--splitf__open_call_open__inner_out__other_FALSE.c";
resource R(p: struct vec*) { field cap: int32; owns p->data; owns p->len; owns p->cap; owns p->data[0..4]; fact p->cap == cap; }
void swp(struct vec* n, struct vec* m) { owns a: R(n); owns b: R(m); } by { unfold(a); unfold(b); step(); step(); step(); step(); fold(b); fold(a); step_until(function.exit); close(); }
void f(struct vec* n, struct vec* m, int32* q, int32* z) {
owns l: R(n);
owns l2: R(m);
owns *q;
requires separate(l2, memory(*z));
ensures separate(l2, memory(*z));
} by {
step_until(loop(0).entry);
loop {
invariant 0 <= i;
invariant i <= 3;
invariant separate(l2, memory(*z));
decreases 3 - i;
owns l: R(n);
owns l2: R(m);
owns *q;
maintain by {
step();
step();
loop {
invariant 0 <= j;
invariant j <= 2;
invariant 0 <= i;
invariant i < 3;
invariant separate(l2, memory(*z));
decreases 2 - j;
owns l: R(n);
owns l2: R(m);
owns *q;
maintain by {
unfold(l);
step();
fold(l);
step();
close();
}
}
with (l) {
step();
}
step(swp, { a: l, b: l2 });
with (l) {
step();
}
step();
close();
}
}
step_until(function.exit);
close();
}
