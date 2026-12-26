import click::separation;
verifying "g6--fixed__open_call_open__inner_out__other_FALSE.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void swp(struct vec* n, struct vec* m) { owns R(n); owns R(m); } by { unfold(R(n)); unfold(R(m)); step(); step(); step(); step(); fold(R(m)); fold(R(n)); step_until(function.exit); close(); }
void f(struct vec* n, struct vec* m, int32* q, int32* z) {
owns R(n);
owns R(m);
owns *q;
requires separate(R(m), memory(*z));
ensures separate(R(m), memory(*z));
} by {
step_until(loop(0).entry);
loop {
invariant 0 <= i;
invariant i <= 3;
invariant separate(R(m), memory(*z));
decreases 3 - i;
owns R(n);
owns R(m);
owns *q;
maintain by {
step();
step();
loop {
invariant 0 <= j;
invariant j <= 2;
invariant 0 <= i;
invariant i < 3;
invariant separate(R(m), memory(*z));
decreases 2 - j;
owns R(n);
owns R(m);
owns *q;
maintain by {
unfold(R(n));
step();
fold(R(n));
step();
close();
}
}
with (R(n)) {
step();
}
step();
with (R(n)) {
step();
}
step();
close();
}
}
step_until(function.exit);
close();
}
